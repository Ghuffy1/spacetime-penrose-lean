module

public import JSPPenrose.CoupledSpatialCoefficient

/-! Extension of positive coordinate metrics and tensor fields by a compact cutoff. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactProfileExtension
noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Elementwise

def fullMetricExtension (cutoff : SpatialPoint → ℝ) (leaf : TensorField) : TensorField :=
  fun point => (1 : CovariantTensor) + cutoff point • (leaf point - 1)

def fullTensorExtension (cutoff : SpatialPoint → ℝ) (tensor : TensorField) : TensorField :=
  fun point => cutoff point • tensor point

theorem fullMetricExtension_contDiff (cutoff : SpatialPoint → ℝ) (leaf : TensorField)
    (hcutoff : ContDiff ℝ ∞ cutoff) (domain : Set SpatialPoint)
    (hsupport : tsupport cutoff ⊆ domain)
    (hleaf : ∀ point ∈ domain, ContDiffAt ℝ ∞ leaf point) :
    ContDiff ℝ ∞ (fullMetricExtension cutoff leaf) := by
  apply contDiff_iff_contDiffAt.mpr
  intro point
  by_cases hpoint : point ∈ tsupport cutoff
  · exact contDiffAt_const.add (hcutoff.contDiffAt.smul ((hleaf point (hsupport hpoint)).sub contDiffAt_const))
  · have hzero := notMem_tsupport_iff_eventuallyEq.mp hpoint
    apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : SpatialPoint => (1 : CovariantTensor)) point).congr_of_eventuallyEq
    filter_upwards [hzero] with other hother
    simp only [fullMetricExtension, hother, Pi.zero_apply, zero_smul, add_zero]

theorem fullTensorExtension_contDiff (cutoff : SpatialPoint → ℝ) (tensor : TensorField)
    (hcutoff : ContDiff ℝ ∞ cutoff) (domain : Set SpatialPoint)
    (hsupport : tsupport cutoff ⊆ domain)
    (htensor : ∀ point ∈ domain, ContDiffAt ℝ ∞ tensor point) :
    ContDiff ℝ ∞ (fullTensorExtension cutoff tensor) := by
  apply contDiff_iff_contDiffAt.mpr
  intro point
  by_cases hpoint : point ∈ tsupport cutoff
  · exact hcutoff.contDiffAt.smul (htensor point (hsupport hpoint))
  · have hzero := notMem_tsupport_iff_eventuallyEq.mp hpoint
    apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : SpatialPoint => (0 : CovariantTensor)) point).congr_of_eventuallyEq
    filter_upwards [hzero] with other hother
    simp only [fullTensorExtension, hother, Pi.zero_apply, zero_smul]

theorem fullMetricExtension_positive (cutoff : SpatialPoint → ℝ) (leaf : TensorField)
    (domain : Set SpatialPoint) (hsupport : tsupport cutoff ⊆ domain)
    (hcutoff : ∀ point, cutoff point ∈ Icc (0 : ℝ) 1)
    (hleaf : ∀ point ∈ domain, (leaf point).PosDef) (point : SpatialPoint) :
    (fullMetricExtension cutoff leaf point).PosDef := by
  have hidentity : (1 : CovariantTensor).PosDef := Matrix.PosDef.one
  by_cases hzero : cutoff point = 0
  · simpa only [fullMetricExtension, hzero, zero_smul, add_zero] using hidentity
  · have hpoint : point ∈ domain := hsupport (subset_tsupport cutoff hzero)
    have hpositive := (hleaf point hpoint).smul (lt_of_le_of_ne (hcutoff point).1 (Ne.symm hzero))
    have hsemidefinite := hidentity.posSemidef.smul (sub_nonneg.mpr (hcutoff point).2)
    have hsum := hpositive.add_posSemidef hsemidefinite
    have hblend : fullMetricExtension cutoff leaf point =
        cutoff point • leaf point + (1 - cutoff point) • (1 : CovariantTensor) := by
      ext first second
      simp only [fullMetricExtension, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hblend]
    exact hsum

end
end JSPPenrose.CompactProfileExtension
