import JSPPenrose.AMOuterHopfLinear
import JSPPenrose.AMOuterHopfNearest
import JSPPenrose.AMOuterHopf

/-! Contact with a marginal obstacle is relatively open under interior and edge barrier inequalities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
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

namespace Hopf

variable {z x : BoundaryPoint M} {w : SpatialPoint}

theorem transverse_height (hf : BoundaryHeight D f)
    (hx : x.val ∈ (chartAt (EuclideanHalfSpace 3) z.val).source)
    (v : SpatialTangent x.val) (hv : mvfderiv (I:=𝓡∂ 3) (BoundaryPoint.height z) x.val v = 0) :
    mvfderiv (I:=𝓡∂ 3) f x.val v = 0 := by
  have hn : D.metric.inner x.val (D.unitGradient f x.val) v = 0 := by
    rw [hf.normal x,D.boundaryUnitNormal_eq_extension z x hx,boundaryNormalExtension,
      D.unitGradient_pairing,hv,mul_zero]
  rw [D.unitGradient_pairing] at hn
  exact (mul_eq_zero.mp hn).resolve_left (inv_ne_zero (D.gradient_norm_pos (hf.regular x)).ne')

theorem Nearest.transverse (h : Nearest S T z x w) (hf : BoundaryHeight D f)
    (hg : g =ᶠ[𝓝 x.val] tangentTest (extChartAt (𝓡∂ 3) z.val x.val) w ∘ extChartAt (𝓡∂ 3) z.val) :
    Transverse f g x.val := by
  let c := extChartAt (𝓡∂ 3) z.val
  let a := c x.val
  let v := (mfderiv (𝓡∂ 3) 𝓘(ℝ,SpatialPoint) c x.val).inverse (a-w)
  have hm := isInvertible_mfderiv_extChartAt (I:=𝓡∂ 3) (x:=z.val)
    (show x.val ∈ c.source by simpa only [c,extChartAt_source] using h.source)
  have hv : mfderiv (𝓡∂ 3) 𝓘(ℝ,SpatialPoint) c x.val v = a-w := hm.self_apply_inverse _
  refine ⟨v,transverse_height hf h.source v ?_,?_⟩
  · rw [BoundaryPoint.height_derivative _ h.source,hv]
    change a 0 - w 0 = 0
    have ha : a 0 = 0 := BoundaryPoint.height_on_boundary z x h.source
    rw [ha,h.tangent,sub_zero]
  have hd := (tangent_smooth a w).differentiable (by simp) a
  have hu := mvfderiv_comp_apply x.val hd.mdifferentiableAt
    (mdifferentiableAt_extChartAt (I:=𝓡∂ 3) h.source) v
  rw [mvfderiv_eq_fderiv,hv] at hu
  rw [show mvfderiv (I:=𝓡∂ 3) g x.val =
    mvfderiv (I:=𝓡∂ 3) (tangentTest a w ∘ c) x.val from hg.mfderiv_eq,hu]
  exact tangent_derivative h.distinct

variable [SigmaCompactSpace M]
theorem Nearest.touch (h : Nearest S T z x w) (hf : BoundaryHeight D f) :
    ∃ g, Touch S x.val f g := by
  let c := extChartAt (𝓡∂ 3) z.val
  let a := c x.val
  have hx : x.val ∈ c.source := by simpa only [c,extChartAt_source] using h.source
  have he : ∀ᶠ y in 𝓝 x.val, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (tangentTest a w ∘ c) y := by
    filter_upwards [extChartAt_source_mem_nhds' hx] with y hy
    exact (tangent_smooth a w).contMDiff.contMDiffAt.comp y
      (contMDiffAt_extChartAt' (show y ∈ (chartAt (EuclideanHalfSpace 3) z.val).source by
        simpa only [c,extChartAt_source] using hy))
  obtain ⟨g,hg,hg'⟩ := germ_extend he
  refine ⟨g,hf.smooth,hg,hf.vanish x,hg'.self_of_nhds.trans (tangent_zero _ _),hf.regular x,
    h.transverse hf hg',?_⟩
  filter_upwards [regular_near D hf.smooth (hf.regular x),h.property,hg',
    extChartAt_source_mem_nhds' hx] with y hr he hg hy
  refine ⟨hf.nonneg _,⟨hf.zeros hr,fun h => hf.vanish ⟨y,h⟩⟩,?_⟩
  intro hs hb hn
  rw [hg]
  exact tangent_strict (he hs hb) (fun hh => hn (c.injOn hy hx hh))

variable {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}

theorem contact_open (hb : ∀ z : BoundaryPoint M,
    D.boundaryUnitNormal.nullExpansion (B (ConnectedComponents.mk z)) z = 0)
    (hc : IsClosed S) (hi : FreeBarrier D S) (he : EdgeBarrier D S T)
    (hp : p ∈ S) (hu : T ∈ 𝓝 p) (hz : p ∈ (𝓡∂ 3).boundary M) :
    ∀ᶠ y in 𝓝 p, y ∈ (𝓡∂ 3).boundary M → y ∈ S := by
  by_contra hn
  obtain ⟨z,x,w,h⟩ := nearest hc hu hp hz hn
  obtain ⟨f,hf,hh⟩ := choose_height D x
  obtain ⟨g,hg⟩ := h.touch hf
  exact hg.impossible hc hi (marginal_linear x hb hf hh hg.test) he h.mem h.inside

end Hopf

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
