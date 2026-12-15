module

public import JSPPenrose.FrobeniusHessian
public import JSPPenrose.HilbertMeanEnergy
public import JSPPenrose.ConstantHarmonicHessianHolder

/-!
Hessian mean and excess are the ordinary Hilbert-space mean and squared
deviation of its nine coordinate entries. This identifies the scalar
excess integrals used by the comparison argument with Hilbert-space
energy, and gives the mean-increment estimate on nested regions.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev

def hessianReference (reference : CovariantTensor) : HessianEntrySpace :=
  WithLp.toLp 2 fun pair => reference pair.1 pair.2

def hessianMean (function : SpatialPoint → ℝ) (region : Set SpatialPoint) : HessianEntrySpace :=
  average (volume.restrict region) (frobeniusHessian function)

def hessianMeanMatrix (function : SpatialPoint → ℝ) (region : Set SpatialPoint) : CovariantTensor :=
  fun row column => hessianMean function region (row, column)

def hessianMeanEnergy (function : SpatialPoint → ℝ) (region : Set SpatialPoint) : ℝ :=
  ∫ point in region, hessianExcessSquare function (hessianMeanMatrix function region) point

theorem hessianExcessSquare_eq_norm_sub
    (function : SpatialPoint → ℝ) (reference : CovariantTensor) (point : SpatialPoint) :
    hessianExcessSquare function reference point =
      ‖frobeniusHessian function point - hessianReference reference‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [frobeniusHessian, hessianReference, PiLp.sub_apply, PiLp.toLp_apply,
    hessianExcessSquare, Fintype.sum_prod_type]

theorem hessianReference_meanMatrix (function : SpatialPoint → ℝ) (region : Set SpatialPoint) :
    hessianReference (hessianMeanMatrix function region) = hessianMean function region := by
  apply PiLp.ext
  intro pair
  rfl

theorem hessianMeanEnergy_eq_deviationEnergy (function : SpatialPoint → ℝ) (region : Set SpatialPoint) :
    hessianMeanEnergy function region =
      Campanato.deviationEnergy (volume.restrict region) (frobeniusHessian function)
        (hessianMean function region) := by
  unfold hessianMeanEnergy Campanato.deviationEnergy
  apply integral_congr_ae
  exact Eventually.of_forall fun point => by
    rw [hessianExcessSquare_eq_norm_sub, hessianReference_meanMatrix]

theorem frobeniusHessian_memLp_of_smooth
    (function : SpatialPoint → ℝ) (region : Set SpatialPoint) (hcompact : IsCompact region)
    (hmeasurable : MeasurableSet region)
    (hfunction : ∀ point ∈ region, ContDiffAt ℝ (⊤ : ℕ∞) function point) :
    MemLp (frobeniusHessian function) 2 (volume.restrict region) := by
  let : IsFiniteMeasure (volume.restrict region) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hcompact.measure_lt_top⟩
  have hcontinuous := continuousOn_frobeniusHessian function region hfunction
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn hcontinuous
  exact MemLp.of_bound (hcontinuous.aestronglyMeasurable hmeasurable) bound
    ((ae_restrict_mem hmeasurable).mono fun point hpoint => hbound point hpoint)

theorem hessian_mean_minimizes_excess
    (function : SpatialPoint → ℝ) (region : Set SpatialPoint)
    [IsFiniteMeasure (volume.restrict region)]
    (hfunction : MemLp (frobeniusHessian function) 2 (volume.restrict region))
    (reference : CovariantTensor) :
    hessianMeanEnergy function region ≤
      ∫ point in region, hessianExcessSquare function reference point := by
  have h := Campanato.mean_minimizes_deviation_energy (volume.restrict region)
    (frobeniusHessian function) hfunction (hessianReference reference)
  change Campanato.deviationEnergy (volume.restrict region) (frobeniusHessian function)
      (hessianMean function region) ≤
    Campanato.deviationEnergy (volume.restrict region) (frobeniusHessian function)
      (hessianReference reference) at h
  rw [← hessianMeanEnergy_eq_deviationEnergy] at h
  convert h using 1
  unfold Campanato.deviationEnergy
  apply integral_congr_ae
  exact Eventually.of_forall fun point => hessianExcessSquare_eq_norm_sub function reference point

theorem hessian_energy_decomposition
    (function : SpatialPoint → ℝ) (region : Set SpatialPoint)
    [IsFiniteMeasure (volume.restrict region)]
    (hfunction : MemLp (frobeniusHessian function) 2 (volume.restrict region)) :
    (∫ point in region, hessianSquare function point) =
      hessianMeanEnergy function region + volume.real region * ‖hessianMean function region‖ ^ 2 := by
  have h := Campanato.deviation_energy_decomposition (volume.restrict region)
    (frobeniusHessian function) hfunction 0
  change (∫ point in region, ‖frobeniusHessian function point - 0‖ ^ 2) = _ at h
  simp only [sub_zero, norm_frobeniusHessian_sq,
    MeasureTheory.measureReal_restrict_apply_univ] at h
  change (∫ point in region, hessianSquare function point) =
    Campanato.deviationEnergy (volume.restrict region) (frobeniusHessian function)
      (hessianMean function region) + volume.real region * ‖hessianMean function region‖ ^ 2 at h
  rw [← hessianMeanEnergy_eq_deviationEnergy] at h
  exact h

theorem hessian_mean_increment_sq_le
    (function : SpatialPoint → ℝ) {inner outer : Set SpatialPoint} (hsubset : inner ⊆ outer)
    [IsFiniteMeasure (volume.restrict inner)] [IsFiniteMeasure (volume.restrict outer)]
    (hfunction : MemLp (frobeniusHessian function) 2 (volume.restrict outer)) :
    volume.real inner * ‖hessianMean function inner - hessianMean function outer‖ ^ 2 ≤
      hessianMeanEnergy function outer := by
  have h := Campanato.nested_mean_increment_sq_le_energy volume hsubset
    (frobeniusHessian function) hfunction
  simpa only [hessianMean, hessianMeanEnergy_eq_deviationEnergy,
    MeasureTheory.measureReal_restrict_apply_univ] using h

end

end JSPPenrose.CompactFlatHessian
