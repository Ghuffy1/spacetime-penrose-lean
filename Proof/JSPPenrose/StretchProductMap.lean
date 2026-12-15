import JSPPenrose.StretchHomeomorphism
import JSPPenrose.CommonPatchLeaf
import JSPPenrose.ProfileNativeFields

/-! Derivative of a product time substitution in the product manifold model. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}


open FiberBundle RestCorrection
variable {ψ : M → ℝ} (hψ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ ψ)
set_option maxHeartbeats 450000


variable {m β a₀ : ℝ} {a : M → ℝ} {σ : HorizonSign}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f)
    (ha : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ a)

open ProductCollar
variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
    [IsManifold (𝓡 2) ∞ S] {C u : ℝ}

def retime (S : Type*) [TopologicalSpace S] (C u : ℝ) : (S × ℝ) ≃ₜ (S × ℝ) :=
  (Homeomorph.refl S).prodCongr (stretchHomeo C u)

omit [IsManifold (𝓡 2) ∞ S] in
theorem retime.smooth (C u : ℝ) : ContMDiff model model ∞ (retime S C u) :=
  contMDiff_fst.prodMk ((stretchTime.smooth C u).contMDiff.comp contMDiff_snd)

omit [IsManifold (𝓡 2) ∞ S] in
theorem retime.back (C u : ℝ) : ContMDiff model model ∞ (retime S C u).symm :=
  contMDiff_fst.prodMk ((stretchHomeo.smooth_back C u).contMDiff.comp contMDiff_snd)

omit [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S] in
theorem retime.value (z : S × ℝ) : retime S C u z = (z.1,stretchTime C u z.2) := rfl

omit [IsManifold (𝓡 2) ∞ S] in
theorem time_on_product {g : ℝ → ℝ} {s : ℝ} (z : S × ℝ) (hg : HasDerivAt g s z.2)
    (v : ProductCollar.Tangent z) :
    mvfderiv (I:=model) (g ∘ Prod.snd) z v = s*v.2 := by
  have he := mvfderiv_comp_apply z hg.differentiableAt.mdifferentiableAt
    (mdifferentiableAt_snd (I:=𝓡 2) (I':=𝓘(ℝ,ℝ))) v
  rw [mfderiv_snd,mvfderiv_eq_fderiv] at he
  rw [he, hg.hasFDerivAt.fderiv]
  change v.2 * s = _
  ring

omit [IsManifold (𝓡 2) ∞ S] in
theorem retime.derivative (C u : ℝ) (z : S × ℝ) (v : ProductCollar.Tangent z) :
    (mfderiv model model (retime S C u) z v : SurfacePoint × ℝ) =
      (v.1,stretchSpeed C z.2*v.2) := by
  change mfderiv model model (fun y : S × ℝ => (y.1,(stretchTime C u ∘ Prod.snd) y)) z v = _
  have hf : MDifferentiableAt model 𝓘(ℝ,ℝ) (stretchTime C u ∘ Prod.snd) z :=
    ((stretchTime.smooth C u).contMDiff.comp contMDiff_snd).mdifferentiableAt (by simp)
  rw [mfderiv_prodMk mdifferentiableAt_fst hf,mfderiv_fst]
  exact Prod.ext rfl (time_on_product z (stretchTime.derivative C u _) v)

end JSPPenrose.FixedProfileJet.ExhaustionData
