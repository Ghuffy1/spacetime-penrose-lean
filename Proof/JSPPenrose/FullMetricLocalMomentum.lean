import JSPPenrose.FullMetricQuotient

/-!
A common cutoff localizes the original trace-reversed momentum tensors
without changing their matched normal rows. The original constraints are
recovered through equality of the full metric and tensor germs.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Elementwise

def fullTraceReversedField (metric tensor : TensorField) : TensorField :=
  fun point => tensor point - tensorTrace metric tensor point • metric point

theorem fullTraceReversedField_contDiffAt (metric tensor : TensorField)
    {point : SpatialPoint} (hmetric : ContDiffAt ℝ ∞ metric point)
    (htensor : ContDiffAt ℝ ∞ tensor point) (hdet : (metric point).det ≠ 0) :
    ContDiffAt ℝ ∞ (fullTraceReversedField metric tensor) point :=
  htensor.sub ((contDiffAt_tensorTrace hmetric htensor hdet).smul hmetric)

theorem fullReconstructedTensor_original (metric tensor : CovariantTensor)
    (hsymmetric : metric.IsSymm) (hdet : metric.det ≠ 0) :
    fullReconstructedTensor metric (tensor - fullTensorTrace metric tensor • metric) = tensor := by
  unfold fullReconstructedTensor
  rw [fullTensorTrace_sub_smul, fullTensorTrace_metric metric hsymmetric hdet]
  ext row column
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem fullInverseTraceReversal_original (metric tensor : TensorField)
    (point : SpatialPoint) (hdet : (metric point).det ≠ 0) (hsymmetric : (metric point).IsSymm) :
    fullInverseTraceReversal metric (fullTraceReversedField metric tensor) point = tensor point :=
  fullReconstructedTensor_original (metric point) (tensor point) hsymmetric hdet

def fullLocalizedMomentum (cutoff : SpatialPoint → ℝ) (leaf : TensorField)
    (tensor : TensorField) : TensorField :=
  fullTensorExtension cutoff (fullTraceReversedField leaf tensor)

theorem fullLocalizedMomentum_contDiff (cutoff : SpatialPoint → ℝ)
    (leaf : TensorField) (tensor : TensorField) (domain : Set SpatialPoint)
    (hcutoff : ContDiff ℝ ∞ cutoff) (hsupport : tsupport cutoff ⊆ domain)
    (hleaf : ∀ point ∈ domain, ContDiffAt ℝ ∞ leaf point)
    (htensor : ∀ point ∈ domain, ContDiffAt ℝ ∞ tensor point)
    (hdet : ∀ point ∈ domain, (leaf point).det ≠ 0) :
    ContDiff ℝ ∞ (fullLocalizedMomentum cutoff leaf tensor) :=
  fullTensorExtension_contDiff cutoff _ hcutoff domain hsupport
    (fun point hpoint => fullTraceReversedField_contDiffAt leaf tensor
      (hleaf point hpoint) (htensor point hpoint) (hdet point hpoint))

theorem fullLocalizedMomentum_symmetric (cutoff : SpatialPoint → ℝ)
    (leaf : TensorField) (tensor : TensorField) (domain : Set SpatialPoint)
    (hsupport : tsupport cutoff ⊆ domain)
    (hleaf : ∀ point ∈ domain, ∀ first second, leaf point first second = leaf point second first)
    (htensor : ∀ point ∈ domain, ∀ first second, tensor point first second = tensor point second first)
    (point : SpatialPoint) (first second : SpatialIndex) :
    fullLocalizedMomentum cutoff leaf tensor point first second =
      fullLocalizedMomentum cutoff leaf tensor point second first := by
  apply fullTensorExtension_symmetric cutoff _ domain hsupport _ point first second
  intro other hother row column
  simp only [fullTraceReversedField, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    htensor other hother row column, hleaf other hother row column]

theorem fullLocalizedMomentum_match (cutoff : SpatialPoint → ℝ)
    (reference joined : TensorField) (referenceTensor joinedTensor : TensorField)
    (domain : Set SpatialPoint) (hsupport : tsupport cutoff ⊆ domain)
    (hmatch : ∀ point : SurfacePoint, leafInclusion 0 point ∈ domain → ∀ index,
      fullTraceReversedField reference referenceTensor (leafInclusion 0 point) 0 index =
        fullTraceReversedField joined joinedTensor (leafInclusion 0 point) 0 index)
    (point : SurfacePoint) (index : SpatialIndex) :
    (fullLocalizedMomentum cutoff joined joinedTensor (leafInclusion 0 point) -
      fullLocalizedMomentum cutoff reference referenceTensor (leafInclusion 0 point)) 0 index = 0 := by
  by_cases hzero : cutoff (leafInclusion 0 point) = 0
  · simp only [fullLocalizedMomentum, fullTensorExtension, hzero, zero_smul, sub_self, Matrix.zero_apply]
  · have hrow := hmatch point (hsupport (subset_tsupport cutoff hzero)) index
    simp only [fullLocalizedMomentum, fullTensorExtension, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, hrow, sub_self]

theorem fullLocalizedMomentum_germ (cutoff : SpatialPoint → ℝ)
    (leaf : TensorField) (tensor : TensorField) (point : SpatialPoint)
    (hcutoff : cutoff =ᶠ[𝓝 point] (fun _ => 1)) :
    fullLocalizedMomentum cutoff leaf tensor =ᶠ[𝓝 point] fullTraceReversedField leaf tensor := by
  filter_upwards [hcutoff] with other hother
  simp only [fullLocalizedMomentum, fullTensorExtension, hother, one_smul]

theorem fullLocalizedConstraint_germ
    (cutoff : SpatialPoint → ℝ) (leaf extendedLeaf : TensorField) (tensor : TensorField)
    (point : SpatialPoint) (hleaf : ContDiffAt ℝ ∞ leaf point)
    (hdet : (leaf point).det ≠ 0)
    (hsymmetric : ∀ᶠ other in 𝓝 point, ∀ first second, leaf other first second = leaf other second first)
    (hcutoff : cutoff =ᶠ[𝓝 point] (fun _ => 1))
    (hextended : extendedLeaf =ᶠ[𝓝 point] leaf) :
    energyDensity extendedLeaf
        (fullInverseTraceReversal extendedLeaf (fullLocalizedMomentum cutoff leaf tensor)) point =
      energyDensity leaf tensor point ∧
    momentumNormSq extendedLeaf
        (fullInverseTraceReversal extendedLeaf (fullLocalizedMomentum cutoff leaf tensor)) point =
      momentumNormSq leaf tensor point := by
  have hmomentum := fullLocalizedMomentum_germ cutoff leaf tensor point hcutoff
  have hinverse := fullInverseTraceReversal_congr hextended hmomentum
  have hdetContinuous : ContinuousAt (fun other => (leaf other).det) point :=
    continuous_id.matrix_det.continuousAt.comp hleaf.continuousAt
  have hdetNear : ∀ᶠ other in 𝓝 point, (leaf other).det ≠ 0 := hdetContinuous.eventually_ne hdet
  have hrecovery : fullInverseTraceReversal leaf (fullTraceReversedField leaf tensor) =ᶠ[𝓝 point]
      tensor := by
    filter_upwards [hdetNear, hsymmetric] with other hother hotherSymmetric
    exact fullInverseTraceReversal_original leaf tensor other hother
      (Matrix.IsSymm.ext (fun row column => hotherSymmetric column row))
  have hactual := hinverse.trans hrecovery
  exact ⟨energyDensity_congr hextended hactual, momentumNormSq_congr hextended hactual⟩

end

end JSPPenrose.CollarCoordinates
