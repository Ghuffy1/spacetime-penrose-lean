import FrozenWithinFields
import IntrinsicWithinHessian
import JSPPenrose.FiniteTensorContinuity

/-! The principal tensor using the derivative within the closed cut. -/
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.IntrinsicFixedProfileWithin

noncomputable section
set_option maxHeartbeats 1400000

open Bundle CoupledWarp FiberBundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem tensorEvaluation_contMDiffWithinAt_order
    {order : ℕ∞ω} (horder : order ≤ ∞)
    {tensor : IntrinsicTensorField M} {region : Set M} {point : M}
    (htensor : ContMDiffWithinAt (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) order
      (fun other => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) other (tensor other)) region point)
    {first second : SpatialVectorField M}
    (hfirst : ContMDiffWithinAt (𝓡∂ 3) (𝓡∂ 3).tangent order
      (fun other => TotalSpace.mk' SpatialPoint other (first other)) region point)
    (hsecond : ContMDiffWithinAt (𝓡∂ 3) (𝓡∂ 3).tangent order
      (fun other => TotalSpace.mk' SpatialPoint other (second other)) region point) :
    ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ) order
      (fun other => tensor other (first other) (second other)) region point := by
  letI : ENat.LEInfty order := ⟨horder⟩
  have h := ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := SpatialPoint) (F₂ := SpatialPoint)
    htensor hfirst hsecond
  exact (contMDiffWithinAt_totalSpace_iff.mp h).2

private theorem bilinear_contMDiffWithinAt_of_evaluations
    {order : ℕ∞ω} {region : Set M} {point : M}
    {family : M → SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ}
    (heval : ∀ first second, ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ) order
      (fun other => family other first second) region point) :
    ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
      order family region point := by
  rw [contMDiffWithinAt_iff_source]
  apply contMDiffWithinAt_iff_contDiffWithinAt.mpr
  apply contDiffWithinAt_clm_apply.mpr
  intro first
  apply contDiffWithinAt_clm_apply.mpr
  intro second
  exact contMDiffWithinAt_iff_contDiffWithinAt.mp
    (contMDiffWithinAt_iff_source.mp (heval first second))

def principalTensor (data : SmoothInitialData M) (region : Set M)
    (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale) :
    IntrinsicTensorField M := fun point =>
  data.metric.inner point - correction data region prescribed function scale hscale point •
    (mvfderivWithin (I := 𝓡∂ 3) function region point).smulRight
      (mvfderivWithin (I := 𝓡∂ 3) function region point)

theorem principalTensor_contMDiffOn_one
    (data : SmoothInitialData M) (region : Set M)
    (hunique : UniqueMDiffOn (𝓡∂ 3) region) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale)
    (hprescribed : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed region)
    (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function region) :
    ContMDiffOn (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) 1
      (fun point => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
        point (principalTensor data region prescribed function scale hscale point)) region := by
  have horder : (1 : ℕ∞ω) ≤ ∞ := by simp
  intro point hp
  have hc := (scalar_fields_contMDiffOn_one data region hunique
    prescribed function scale hscale hprescribed hfunction).2.2.1 point hp
  let e := trivializationAt SpatialPoint (SpatialTangent : M → Type _) point
  have he : point ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hvector (vector : SpatialPoint) : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (e.symmL ℝ other vector)) point := by
    have hconstant : ContMDiffAt (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint)) ∞
        (fun other => TotalSpace.mk' SpatialPoint (E := Bundle.Trivial M SpatialPoint) other vector) point :=
      contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id, contMDiffAt_const⟩
    have hinverse : ContMDiffAt (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint)) ∞
        (fun other => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint)
          (E := fun x : M => SpatialPoint →L[ℝ] SpatialTangent x) other (e.symmL ℝ other)) point :=
      e.contMDiffAt_symmL (IB := 𝓡∂ 3) (n := ∞) he
    exact hinverse.clm_bundle_apply hconstant
  apply (contMDiffWithinAt_hom_bundle _).mpr
  refine ⟨contMDiffWithinAt_id, ?_⟩
  apply bilinear_contMDiffWithinAt_of_evaluations
  intro first second
  have hfirst := (hfunction point hp).mvfderivWithin
    (((hvector first).of_le horder).contMDiffWithinAt) le_rfl hunique hp
  have hsecond := (hfunction point hp).mvfderivWithin
    (((hvector second).of_le horder).contMDiffWithinAt) le_rfl hunique hp
  have hpair := ((SmoothInitialData.tensorEvaluation_smoothAt (data.metric.contMDiff point)
    (hvector first) (hvector second)).of_le horder).contMDiffWithinAt (s := region)
  apply (hpair.sub ((hc.mul hfirst).mul hsecond)).congr_of_eventuallyEq_of_mem ?_ hp
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_baseSet.mem_nhds he)] with other hother
  have triv : other ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) point).baseSet := Set.mem_univ _
  simp only [principalTensor, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    inCoordinates_apply_eq₂ hother hother triv,
    Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_apply, Pi.mul_apply, mul_assoc, e.symmL_apply hother]
  <;> rfl

theorem principalTensor_eq_of_mem_interior (data : SmoothInitialData M) (region : Set M)
    (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale)
    {point : M} (hpoint : point ∈ interior region) :
    principalTensor data region prescribed function scale hscale point =
      IntrinsicFixedProfileSecondMap.principalTensor data prescribed function scale hscale point := by
  simp only [principalTensor, IntrinsicFixedProfileSecondMap.principalTensor,
    (fields_eq_of_mem_interior data region prescribed function scale hscale hpoint).2.2.2.1,
    SmoothInitialData.mvfderivWithin_eq_of_mem_interior region function hpoint]

end

end JSPPenrose.IntrinsicFixedProfileWithin
