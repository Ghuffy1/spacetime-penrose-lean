import JSPPenrose.ExitTimeReverse

/-! Transport the product velocity through an arbitrary smooth map that reverses exit time. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
    {p : M} {x : ℝ × S}
local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)

open ProductCollar
omit [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡 2) ∞ S] in
theorem reverseExit_derivative {E : M → S × ℝ} {f : M → M}
    (hE : MDifferentiableAt (𝓡∂ 3) model E p)
    (hE' : MDifferentiableAt (𝓡∂ 3) model E (f p))
    (hf : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) f p)
    (he : (E ∘ f) =ᶠ[𝓝 p] reverseExit ∘ E) (v : SpatialTangent p) :
    (mfderiv (𝓡∂ 3) model E (f p) (mfderiv (𝓡∂ 3) (𝓡∂ 3) f p v) : SurfacePoint × ℝ) =
      ((mfderiv (𝓡∂ 3) model E p v).1,-(mfderiv (𝓡∂ 3) model E p v).2) := by
  have h := he.mfderiv_eq (I:=𝓡∂ 3) (I':=model)
  rw [mfderiv_comp p hE' hf,mfderiv_comp p (reverseExit_smooth.mdifferentiableAt (by simp)) hE] at h
  exact (DFunLike.congr_fun h v).trans (reverseExit_vector (E p) _)

end JSPPenrose.FixedProfileJet.ExhaustionData
