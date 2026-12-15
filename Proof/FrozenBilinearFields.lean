import GeneralVectorLoad
import GeneralScalarLoad
import JSPPenrose.FiniteScalarCalculus
import JSPPenrose.OriginalABPairing

/-! The principal tensor and the raised drift of the frozen profile. -/
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.IntrinsicFixedProfileSecondMap

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open CoupledWarp
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]


omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
private theorem bilinear_contMDiffAt_one_of_evaluations
    {family : M → SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ} {point : M}
    (heval : ∀ first second, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1
      (fun other => family other first second) point) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) 1 family point := by
  rw [contMDiffAt_iff_source]
  apply contMDiffWithinAt_iff_contDiffWithinAt.mpr
  apply contDiffWithinAt_clm_apply.mpr
  intro first
  apply contDiffWithinAt_clm_apply.mpr
  intro second
  exact contMDiffWithinAt_iff_contDiffWithinAt.mp (contMDiffAt_iff_source.mp (heval first second))

omit [T2Space M] in
theorem principalTensor_contMDiffAt_one (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) {point : M}
    (hprescribed : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed point)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point) :
    ContMDiffAt (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) 1
      (fun other => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
        other (principalTensor data prescribed function scale hscale other)) point := by
  have hc := (scalar_fields_contMDiffAt_one data prescribed function scale hscale hprescribed hfunction).2.2.1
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
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  apply bilinear_contMDiffAt_one_of_evaluations
  intro first second
  have hfirst := hfunction.mvfderiv ((hvector first).of_le (by simp)) (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hsecond := hfunction.mvfderiv ((hvector second).of_le (by simp)) (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hpair := (SmoothInitialData.tensorEvaluation_smoothAt (data.metric.contMDiff point)
    (hvector first) (hvector second)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  apply (hpair.sub ((hc.mul hfirst).mul hsecond)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with other hother
  have triv : other ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) point).baseSet := Set.mem_univ _
  simp only [inCoordinates_apply_eq₂ hother hother triv,principalTensor_apply,
    Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_apply, Pi.mul_apply, e.symmL_apply hother]
  rfl

end
end JSPPenrose.IntrinsicFixedProfileSecondMap
