import JSPPenrose.AMOuterMinFill
import JSPPenrose.AMOuterMinStrict
import JSPPenrose.AMOuterMinPerturb
import JSPPenrose.AdaptedSurfaceNormal

/-! Smooth interior interfaces of minimizing binary cuts have vanishing mean curvature. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

theorem mean_flip (D : SmoothInitialData M) (hf : C∞ f) (x : M) :
    D.levelMeanCurvature (-f) x = -D.levelMeanCurvature f x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  have hl : D.laplacian (-f) x = -D.laplacian f x := by
    simpa only [neg_one_mul,zero_add] using! D.laplacian_affine f hf 0 (-1) x
  have hh (v w : SpatialTangent x) : D.hessianTensor (-f) x v w = -D.hessianTensor f x v w := by
    simpa only [neg_one_mul,zero_add] using! D.hessianTensor_affine f hf 0 (-1) x v w
  rw [SmoothInitialData.levelMeanCurvature,SmoothInitialData.levelMeanCurvature,hl,hh,
    D.gradient_neg,D.tangentNorm_neg,D.unitGradient_neg,map_neg,map_neg,neg_apply]
  ring

variable [SigmaCompactSpace M]

theorem NonpositiveGain.support (h : NonpositiveGain D E S) (hE : MeasurableSet E)
    (hi : (𝓡∂ 3).IsInteriorPoint p) (hs : S ∈ 𝓝 p) (hp : p ∈ phase D E)
    (hf : C∞ f) (h0 : f p = 0) (hr : mvfderiv (I:=𝓡∂ 3) f p ≠ 0)
    (hsep : ∀ᶠ x in 𝓝 p, x ∈ phase D E → f x ≤ 0) :
    D.levelMeanCurvature f p ≤ 0 := by
  obtain ⟨g,hg,hg0,hgr,hgm,he⟩ := strictify D hi hf hr
  rw [← hgm]
  exact h.strict hE hs hp hg (hg0.trans h0) hgr
    ((he.and hsep).mono fun _ h h' => h.1 (h.2 h'))

theorem RegularInterface.minimal (hf : RegularInterface D E p f)
    (hi : (𝓡∂ 3).IsInteriorPoint p) (h : Optimal D E) :
    D.levelMeanCurvature f p = 0 := by
  let c := insideChart (interiorSmoothCoordinateChart p)
  have hc : p ∈ c.chart.source := ⟨mem_interiorSmoothCoordinateChart_source hi,hi⟩
  have hs := c.chart.open_source.mem_nhds hc
  obtain ⟨ha,hb⟩ := h.both (c:=c) (fun _ h => h.2)
  apply le_antisymm
  · exact ha.support h.1 hi hs hf.mem.1 hf.smooth hf.zero hf.regular
      (hf.sides.mono fun _ h => h.1.mp)
  have hn := hb.support h.1.compl hi hs hf.mem.2 (f:=-f) hf.smooth.neg
    (by rw [Pi.neg_apply,hf.zero,neg_zero])
    (by rw [mvfderiv_neg]; exact neg_ne_zero.mpr hf.regular)
    (hf.sides.mono fun x h => fun he => neg_nonpos.mpr (h.2.mp he))
  rwa [mean_flip D hf.smooth,neg_nonpos] at hn

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
