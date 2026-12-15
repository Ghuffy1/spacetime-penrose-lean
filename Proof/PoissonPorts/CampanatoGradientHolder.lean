module

public import PoissonPorts.GeometricExcessC2

/-!
Geometric L2 mean-excess decay controls the actual gradient of the same
continuous scalar. The reconstructed vector field is identified through
the original weak gradient and the continuous weak derivative theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.Campanato

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open NonlinearEvans

theorem gradient_holder_of_graph_geometric_excess
    (center : SpatialPoint) (radius scale rate bound exponent : ℝ)
    (hradius : 0 < radius) (hscale : 0 < scale) (hscaleSmall : scale < 1)
    (hrate : 0 < rate) (hrateSmall : rate < 1) (hbound : 0 ≤ bound)
    (hexponent : 0 < exponent) (hscaleExponent : scale ^ exponent = rate)
    (function : SpatialPoint → ℝ)
    (hfunction : ContinuousOn function (ball center (2 * radius)))
    (graph : H1amb (ball center (2 * radius)))
    (hgraph : graph ∈ W12 (ball center (2 * radius)))
    (hvalue : (graph 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball center (2 * radius))] function)
    (hexcess : ∀ point ∈ ball center radius, ∀ index : ℕ,
      rmsDeviation (volume.restrict (ball point (radius * scale ^ index)))
        (vectorOfClasses (fun column => graph column.succ)) ≤ bound * rate ^ index) :
    let innerRadius := (1 - scale) * radius / 2
    let holderConstant := 2 * (Real.sqrt ((scale ^ 3)⁻¹) * bound / (1 - rate)) /
      (scale * (1 - scale) * radius) ^ exponent
    ContDiffOn ℝ 1 function (ball center innerRadius) ∧
      HolderOnWith (Real.toNNReal holderConstant) (Real.toNNReal exponent)
        (gradient function) (ball center innerRadius) := by
  dsimp only
  let innerRadius := (1 - scale) * radius / 2
  let region := ball center innerRadius
  let holderConstant := 2 * (Real.sqrt ((scale ^ 3)⁻¹) * bound / (1 - rate)) /
    (scale * (1 - scale) * radius) ^ exponent
  have hinnerLe : innerRadius ≤ radius := by
    dsimp only [innerRadius]
    nlinarith only [hradius, mul_pos hscale hradius]
  have hregionMiddle : region ⊆ ball center radius := ball_subset_ball hinnerLe
  have hregionOuter : region ⊆ ball center (2 * radius) :=
    hregionMiddle.trans (ball_subset_ball (by linarith : radius ≤ 2 * radius))
  letI : IsFiniteMeasure (volume.restrict region) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  obtain ⟨field, _hlimit, _htail, hequal, hholder, hcontinuous⟩ :=
    exists_holder_representative_of_geometric_mean_excess center radius scale rate bound exponent
      hradius hscale hscaleSmall hrate hrateSmall hbound hexponent hscaleExponent
      (vectorOfClasses (fun column => graph column.succ)) (Lp.memLp _) hexcess
  have hfieldEqual : field =ᵐ[volume.restrict region]
      vectorOfClasses (fun column => graph column.succ) :=
    ae_restrict_of_ae_restrict_of_subset hregionMiddle hequal
  let first : SpatialIndex → SpatialPoint → ℝ := fun column point => field point column
  have hfirstContinuous (column : SpatialIndex) : ContinuousOn (first column) region :=
    (EuclideanSpace.proj column).continuous.comp_continuousOn hcontinuous
  have hfirstEqual (column : SpatialIndex) : first column
      =ᵐ[volume.restrict region] graph column.succ := by
    have hvector := ae_restrict_of_ae_restrict_of_subset hregionOuter
      (vectorOfClasses_ae (fun column => graph column.succ))
    filter_upwards [hfieldEqual, hvector] with point hfield hvector
    have hentry := congrArg (fun vector : SpatialPoint => vector column) (hfield.trans hvector)
    simpa only [first, PiLp.toLp_apply] using hentry
  have hvalueLocal : (graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region] function :=
    ae_restrict_of_ae_restrict_of_subset hregionOuter hvalue
  have hweak : HasWeakGradOn region function first :=
    ((EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hgraph).mono hregionOuter).congr_ae
      hvalueLocal (fun column => (hfirstEqual column).symm)
  have hvalueIntegrable : IntegrableOn function region volume :=
    (((Lp.memLp (graph 0)).mono_measure
      (Measure.restrict_mono hregionOuter le_rfl)).integrable (by norm_num)).congr hvalueLocal
  have hfirstIntegrable (column : SpatialIndex) : IntegrableOn (first column) region volume :=
    (((Lp.memLp (graph column.succ)).mono_measure
      (Measure.restrict_mono hregionOuter le_rfl)).integrable (by norm_num)).congr
        (hfirstEqual column).symm
  have hgradient : EqOn (gradient function) field region := by
    intro point hpoint
    have hderivative := hasFDerivAt_of_continuous_weak_gradient isOpen_ball function first
      hvalueIntegrable hfirstIntegrable (hfunction.mono hregionOuter)
      hfirstContinuous hweak hpoint
    ext column
    have hcoordinate : gradient function point column = partialD column function point := by
      change gradient function point column = fderiv ℝ function point (EuclideanSpace.single column 1)
      simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using
        (EllipticPdes.inner_gradient_right function point (EuclideanSpace.single column 1))
    rw [hcoordinate]
    change fderiv ℝ function point (EuclideanSpace.single column 1) = field point column
    simpa only [gradCLM_apply_single, first] using congrArg
      (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (EuclideanSpace.single column 1))
      hderivative.fderiv
  have hconstantNonnegative : 0 ≤ holderConstant := by
    dsimp only [holderConstant]
    exact div_nonneg
      (mul_nonneg (by norm_num)
        (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hbound) (sub_pos.mpr hrateSmall).le))
      (Real.rpow_nonneg (mul_nonneg (mul_nonneg hscale.le (sub_pos.mpr hscaleSmall).le) hradius.le) _)
  refine ⟨contDiffOn_one_of_graph_geometric_excess center radius scale rate bound exponent
    hradius hscale hscaleSmall hrate hrateSmall hbound hexponent hscaleExponent
    function hfunction graph hgraph hvalue hexcess, ?_⟩
  intro firstPoint hfirstPoint secondPoint hsecondPoint
  rw [hgradient hfirstPoint, hgradient hsecondPoint]
  have hreal : dist (field firstPoint) (field secondPoint) ≤
      holderConstant * dist firstPoint secondPoint ^ exponent := by
    simpa only [dist_eq_norm] using hholder firstPoint hfirstPoint secondPoint hsecondPoint
  have h := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul hconstantNonnegative,
    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hexponent.le,
    ← edist_dist, ← edist_dist] at h
  change edist (field firstPoint) (field secondPoint) ≤
    (Real.toNNReal holderConstant : ℝ≥0∞) * edist firstPoint secondPoint ^
      (Real.toNNReal exponent : ℝ)
  simpa only [ENNReal.ofReal, Real.coe_toNNReal exponent hexponent.le] using h

end

end JSPPenrose.Campanato
