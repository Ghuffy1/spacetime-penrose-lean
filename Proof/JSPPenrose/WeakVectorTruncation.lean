module

public import JSPPenrose.WeakSobolevProduct
public import JSPPenrose.CoordinateRegularizedNormDerivative

/-!
Componentwise truncations of a spatial H1 vector have bounded values and
the same pointwise L2 majorants as the original components. At each point
the vector and its derivative fields eventually agree with the originals.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff NNReal ENNReal BigOperators

namespace JSPPenrose.WeakRegularizedSource

def truncatedSpatialVector (radius : ℝ) (vector : SpatialPoint → SpatialPoint)
    (point : SpatialPoint) : SpatialPoint :=
  WithLp.toLp 2 (fun index => symmetricTruncation radius (vector point index))

def truncatedSpatialDerivative (radius : ℝ) (vector : SpatialPoint → SpatialPoint)
    (derivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (index : SpatialIndex) : SpatialPoint → SpatialPoint →L[ℝ] ℝ :=
  fun point => symmetricTruncationDerivative radius (vector point index) (derivative index point)

variable {measure : Measure SpatialPoint} [measure.IsAddHaarMeasure]
  {region : Opens SpatialPoint}

theorem truncatedSpatialVector_weak
    (vector : SpatialPoint → SpatialPoint)
    (derivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hweak : ∀ index, EllipticPdes.HasWeakFDerivOn region
      (fun point => vector point index) (derivative index) measure)
    (radius : ℝ) (hradius : 0 ≤ radius) (index : SpatialIndex) :
    EllipticPdes.HasWeakFDerivOn region (fun point => truncatedSpatialVector radius vector point index)
      (truncatedSpatialDerivative radius vector derivative index) measure :=
  weak_symmetricTruncation (hweak index) radius hradius

theorem truncatedSpatialVector_component_bound
    (radius : ℝ) (hradius : 0 ≤ radius) (vector : SpatialPoint → SpatialPoint)
    (point : SpatialPoint) (index : SpatialIndex) :
    |truncatedSpatialVector radius vector point index| ≤ radius :=
  symmetricTruncation_abs_le_bound radius (vector point index) hradius

theorem truncatedSpatialVector_component_le
    (radius : ℝ) (hradius : 0 ≤ radius) (vector : SpatialPoint → SpatialPoint)
    (point : SpatialPoint) (index : SpatialIndex) :
    |truncatedSpatialVector radius vector point index| ≤ |vector point index| :=
  symmetricTruncation_abs_le_self radius (vector point index) hradius

theorem truncatedSpatialVector_norm_le
    (radius : ℝ) (hradius : 0 ≤ radius) (vector : SpatialPoint → SpatialPoint)
    (point : SpatialPoint) : ‖truncatedSpatialVector radius vector point‖ ≤ ‖vector point‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro index _
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [Real.norm_eq_abs] using truncatedSpatialVector_component_le radius hradius vector point index

omit [measure.IsAddHaarMeasure] in
theorem truncatedSpatialVector_measurable
    (radius : ℝ) (vector : SpatialPoint → SpatialPoint)
    (hvector : AEStronglyMeasurable vector (measure.restrict region)) :
    AEStronglyMeasurable (truncatedSpatialVector radius vector) (measure.restrict region) := by
  let truncate : SpatialPoint → SpatialPoint := fun value =>
    WithLp.toLp 2 (fun index => symmetricTruncation radius (value index))
  have hcontinuous : Continuous truncate := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : SpatialIndex => ℝ)).symm.continuous.comp
    exact continuous_pi (fun index => continuous_const.max
      (continuous_const.min (EuclideanSpace.proj index).continuous))
  exact hcontinuous.comp_aestronglyMeasurable hvector

theorem truncatedSpatialDerivative_memLp
    (radius : ℝ) (_hradius : 0 ≤ radius) (vector : SpatialPoint → SpatialPoint)
    (derivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hvector : ∀ index, AEStronglyMeasurable (fun point => vector point index) (measure.restrict region))
    (hderivative : ∀ index, MemLp (derivative index) 2 (measure.restrict region)) (index : SpatialIndex) :
    MemLp (truncatedSpatialDerivative radius vector derivative index) 2 (measure.restrict region) := by
  have hm : AEStronglyMeasurable (fun point => |vector point index|) (measure.restrict region) :=
    (hvector index).norm
  have hd := (hderivative index).aestronglyMeasurable
  have hmeasurable : AEStronglyMeasurable (truncatedSpatialDerivative radius vector derivative index)
      (measure.restrict region) := by
    have hmeas := hd.indicator₀ (hm.nullMeasurableSet_le
      (aestronglyMeasurable_const : AEStronglyMeasurable
        (fun _ : SpatialPoint => radius) (measure.restrict region)))
    have hequal : ({point : SpatialPoint | |vector point index| ≤ radius}.indicator (derivative index)) =
        truncatedSpatialDerivative radius vector derivative index := by
      funext point
      by_cases hpoint : |vector point index| ≤ radius
      · rw [Set.indicator_of_mem hpoint]
        simp only [truncatedSpatialDerivative, symmetricTruncationDerivative, if_pos hpoint]
      · rw [Set.indicator_of_notMem hpoint]
        simp only [truncatedSpatialDerivative, symmetricTruncationDerivative, if_neg hpoint]
    rw [hequal] at hmeas
    exact hmeas
  exact (hderivative index).of_le hmeasurable (Eventually.of_forall fun point =>
    symmetricTruncationDerivative_norm_le radius (vector point index) (derivative index point))

theorem truncatedSpatialDerivative_le
    (radius : ℝ) (_hradius : 0 ≤ radius) (vector : SpatialPoint → SpatialPoint)
    (derivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (point : SpatialPoint) (index : SpatialIndex) :
    ‖truncatedSpatialDerivative radius vector derivative index point‖ ≤ ‖derivative index point‖ :=
  symmetricTruncationDerivative_norm_le radius (vector point index) (derivative index point)

theorem truncatedSpatialVector_eventually_eq
    (vector : SpatialPoint → SpatialPoint) (point : SpatialPoint) :
    ∀ᶠ radius : ℕ in atTop, truncatedSpatialVector (radius : ℝ) vector point = vector point := by
  have h := eventually_all.mpr (fun index : SpatialIndex =>
    symmetricTruncation_eventually_eq (vector point index))
  filter_upwards [h] with radius hradius
  apply PiLp.ext
  intro index
  exact hradius index

theorem truncatedSpatialDerivative_eventually_eq
    (vector : SpatialPoint → SpatialPoint)
    (derivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (point : SpatialPoint) :
    ∀ᶠ radius : ℕ in atTop,
      (fun index => truncatedSpatialDerivative (radius : ℝ) vector derivative index point) =
        (fun index => derivative index point) := by
  have h := eventually_all.mpr (fun index : SpatialIndex =>
    symmetricTruncationDerivative_eventually_eq (vector point index) (derivative index point))
  filter_upwards [h] with radius hradius
  exact funext hradius

end JSPPenrose.WeakRegularizedSource
