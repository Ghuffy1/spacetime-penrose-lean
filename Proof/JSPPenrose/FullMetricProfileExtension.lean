import JSPPenrose.SeamJetBasics
import JSPPenrose.SeamMomentumFacts
import JSPPenrose.SeamCompactMargins
import JSPPenrose.GaussianSpatialDividedDifference
import JSPPenrose.FullMetricOuterCutoff

/-!
A common compact cutoff extends local full metric and tensor profiles.
Positive matrix extensions preserve the normalized seam inverse row.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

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

theorem fullTensorExtension_symmetric (cutoff : SpatialPoint → ℝ) (tensor : TensorField)
    (domain : Set SpatialPoint) (hsupport : tsupport cutoff ⊆ domain)
    (htensor : ∀ point ∈ domain, ∀ first second, tensor point first second = tensor point second first)
    (point : SpatialPoint) (first second : SpatialIndex) :
    fullTensorExtension cutoff tensor point first second =
      fullTensorExtension cutoff tensor point second first := by
  by_cases hzero : cutoff point = 0
  · simp only [fullTensorExtension, hzero, zero_smul, Matrix.zero_apply]
  · simp only [fullTensorExtension, Matrix.smul_apply, smul_eq_mul,
      htensor point (hsupport (subset_tsupport cutoff hzero)) first second]

theorem fullMetricExtension_seam (cutoff : SpatialPoint → ℝ) (reference joined : TensorField)
    (domain : Set SpatialPoint) (hsupport : tsupport cutoff ⊆ domain)
    (hmatch : ∀ point, leafInclusion 0 point ∈ domain →
      joined (leafInclusion 0 point) = reference (leafInclusion 0 point)) (point : SurfacePoint) :
    fullMetricExtension cutoff joined (leafInclusion 0 point) =
      fullMetricExtension cutoff reference (leafInclusion 0 point) := by
  by_cases hzero : cutoff (leafInclusion 0 point) = 0
  · simp only [fullMetricExtension, hzero, zero_smul]
  · simp only [fullMetricExtension, hmatch point (hsupport (subset_tsupport cutoff hzero))]

theorem fullMetricExtension_normal_row (cutoff : SpatialPoint → ℝ) (metric : TensorField)
    (domain : Set SpatialPoint) (hsupport : tsupport cutoff ⊆ domain)
    (hrow : ∀ point, leafInclusion 0 point ∈ domain → ∀ index,
      metric (leafInclusion 0 point) 0 index = if index = 0 then 1 else 0)
    (point : SurfacePoint) (index : SpatialIndex) :
    fullMetricExtension cutoff metric (leafInclusion 0 point) 0 index = if index = 0 then 1 else 0 := by
  by_cases hzero : cutoff (leafInclusion 0 point) = 0
  · simp only [fullMetricExtension, hzero, zero_smul, add_zero, Matrix.one_apply]
    simp only [show (0 : SpatialIndex) = index ↔ index = 0 from eq_comm]
  · have hinside := hsupport (subset_tsupport cutoff hzero)
    rw [fullMetricExtension, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
      hrow point hinside index, Matrix.one_apply]
    simp only [show (0 : SpatialIndex) = index ↔ index = 0 from eq_comm, sub_self, mul_zero, add_zero]

theorem full_inverse_normal_row (metric : CovariantTensor)
    (hdet : metric.det ≠ 0) (hrow : ∀ index, metric 0 index = if index = 0 then 1 else 0)
    (index : SpatialIndex) : metric⁻¹ 0 index = if index = 0 then 1 else 0 := by
  have hproduct := congrArg (fun matrix : CovariantTensor => matrix 0 index)
    (Matrix.mul_nonsing_inv metric (isUnit_iff_ne_zero.mpr hdet))
  simpa only [Matrix.mul_apply, hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.one_apply, eq_comm] using hproduct

theorem exists_full_local_profile_extensions
    (reference joined referenceTensor joinedTensor : TensorField)
    (compact domain : Set SpatialPoint) (hcompact : IsCompact compact)
    (hopen : IsOpen domain) (hsubset : compact ⊆ domain)
    (hreference : ∀ point ∈ domain, ContDiffAt ℝ ∞ reference point)
    (hjoined : ∀ point ∈ domain, ContDiffAt ℝ ∞ joined point)
    (hreferenceTensor : ∀ point ∈ domain, ContDiffAt ℝ ∞ referenceTensor point)
    (hjoinedTensor : ∀ point ∈ domain, ContDiffAt ℝ ∞ joinedTensor point)
    (hreferencePositive : ∀ point ∈ domain, (reference point).PosDef)
    (hjoinedPositive : ∀ point ∈ domain, (joined point).PosDef)
    (hreferenceTensorSymmetric : ∀ point ∈ domain, ∀ first second,
      referenceTensor point first second = referenceTensor point second first)
    (hjoinedTensorSymmetric : ∀ point ∈ domain, ∀ first second,
      joinedTensor point first second = joinedTensor point second first)
    (hmatch : ∀ point, leafInclusion 0 point ∈ domain →
      joined (leafInclusion 0 point) = reference (leafInclusion 0 point))
    (hrow : ∀ point, leafInclusion 0 point ∈ domain → ∀ index,
      reference (leafInclusion 0 point) 0 index = if index = 0 then 1 else 0) :
    ∃ (cutoff : SpatialPoint → ℝ) (extendedReference extendedJoined extendedReferenceTensor extendedJoinedTensor : TensorField),
      ContDiff ℝ ∞ cutoff ∧ HasCompactSupport cutoff ∧ tsupport cutoff ⊆ domain ∧
      (∀ point, cutoff point ∈ Icc (0 : ℝ) 1) ∧
      extendedReference = fullMetricExtension cutoff reference ∧
      extendedJoined = fullMetricExtension cutoff joined ∧
      extendedReferenceTensor = fullTensorExtension cutoff referenceTensor ∧
      extendedJoinedTensor = fullTensorExtension cutoff joinedTensor ∧
      ContDiff ℝ ∞ extendedReference ∧ ContDiff ℝ ∞ extendedJoined ∧
      ContDiff ℝ ∞ extendedReferenceTensor ∧ ContDiff ℝ ∞ extendedJoinedTensor ∧
      (∀ point, (extendedReference point).PosDef ∧ (extendedJoined point).PosDef) ∧
      (∀ point first second, extendedReferenceTensor point first second = extendedReferenceTensor point second first) ∧
      (∀ point first second, extendedJoinedTensor point first second = extendedJoinedTensor point second first) ∧
      (∀ point, extendedJoined (leafInclusion 0 point) = extendedReference (leafInclusion 0 point)) ∧
      (∀ point index, (extendedReference (leafInclusion 0 point))⁻¹ 0 index = if index = 0 then 1 else 0) ∧
      ∀ point ∈ compact,
        cutoff =ᶠ[𝓝 point] (fun _ => 1) ∧
        extendedReference =ᶠ[𝓝 point] reference ∧ extendedJoined =ᶠ[𝓝 point] joined ∧
        extendedReferenceTensor =ᶠ[𝓝 point] referenceTensor ∧ extendedJoinedTensor =ᶠ[𝓝 point] joinedTensor := by
  obtain ⟨larger, hlarger, hinside, hlargerDomain⟩ := exists_compact_between hcompact hopen hsubset
  obtain ⟨cutoff, hcutoff, hsupport, hsupportDomain, hone, hrange⟩ :=
    Elliptic.exists_smooth_cutoff_one_on_compact hlarger hopen hlargerDomain
  have hpositive (point : SpatialPoint) := fullMetricExtension_positive cutoff reference domain hsupportDomain hrange hreferencePositive point
  refine ⟨cutoff, fullMetricExtension cutoff reference, fullMetricExtension cutoff joined,
    fullTensorExtension cutoff referenceTensor, fullTensorExtension cutoff joinedTensor,
    hcutoff, hsupport, hsupportDomain, hrange, rfl, rfl, rfl, rfl,
    fullMetricExtension_contDiff cutoff reference hcutoff domain hsupportDomain hreference,
    fullMetricExtension_contDiff cutoff joined hcutoff domain hsupportDomain hjoined,
    fullTensorExtension_contDiff cutoff referenceTensor hcutoff domain hsupportDomain hreferenceTensor,
    fullTensorExtension_contDiff cutoff joinedTensor hcutoff domain hsupportDomain hjoinedTensor,
    fun point => ⟨hpositive point,
      fullMetricExtension_positive cutoff joined domain hsupportDomain hrange hjoinedPositive point⟩,
    fullTensorExtension_symmetric cutoff referenceTensor domain hsupportDomain hreferenceTensorSymmetric,
    fullTensorExtension_symmetric cutoff joinedTensor domain hsupportDomain hjoinedTensorSymmetric,
    fullMetricExtension_seam cutoff reference joined domain hsupportDomain hmatch,
    fun point index => full_inverse_normal_row _ (hpositive _).det_pos.ne'
      (fullMetricExtension_normal_row cutoff reference domain hsupportDomain hrow point) index, ?_⟩
  intro point hpoint
  have hnear : larger ∈ 𝓝 point := mem_of_superset (isOpen_interior.mem_nhds (hinside hpoint)) interior_subset
  have hcutoffNear : cutoff =ᶠ[𝓝 point] (fun _ => (1 : ℝ)) := by
    filter_upwards [hnear] with other hother
    exact hone other hother
  refine ⟨hcutoffNear, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hcutoffNear] with other hother
    simp only [fullMetricExtension, hother, one_smul]
    abel
  · filter_upwards [hcutoffNear] with other hother
    simp only [fullMetricExtension, hother, one_smul]
    abel
  · filter_upwards [hcutoffNear] with other hother
    simp only [fullTensorExtension, hother, one_smul]
  · filter_upwards [hcutoffNear] with other hother
    simp only [fullTensorExtension, hother, one_smul]

end

end JSPPenrose.CollarCoordinates
