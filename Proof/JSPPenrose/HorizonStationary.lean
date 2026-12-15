import JSPPenrose.PullbackLie
import JSPPenrose.KruskalSeamNormal

/-! The original Killing equation in arbitrary horizon charts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000


set_option maxHeartbeats 2500000
variable {P : Static M} {m : ℝ} {S : Slice P} {C : P.Isotropic m}

namespace Patch
variable (D : Patch S) {z : SpatialPoint}

open SchwarzschildGraph Static.Isotropic.Realization

variable {D} {future : Bool}

open Kruskal
variable {F : Static.Isotropic.Realization S C} {g : SpatialPoint → Kruskal.Space}

lemma push_second (c : SmoothCoordinateChart M) (S : Slice P) {y : M}
    (hy : y ∈ c.chart.source) (v w : SpatialTangent y) :
    S.curvature c (c.chart y) (push c y v) (push c y w) =
      S.g.secondFundamentalForm y v w := by
  obtain ⟨x,hx,rfl⟩ : ∃ x ∈ c.chart.target, c.chart.symm x = y :=
    ⟨c.chart y,c.chart.map_source hy,c.chart.left_inv hy⟩
  rw [c.chart.right_inv hx,Slice.curvature]
  have h (u : SpatialTangent (c.chart.symm x)) :
      c.inverseDifferential x (push c (c.chart.symm x) u) = u := by
    have he := c.chart_differentiable.symm_comp_deriv hy
    rw [c.chart.right_inv hx] at he
    exact DFunLike.congr_fun he u
  rw [h,h]

def tensor (D : Patch S) (y v w : SpatialPoint) :=
  S.g.secondFundamentalForm (D.j y) (D.J y v) (D.J y w)

theorem local_stationary
    (h : ∀ᶠ y in 𝓝 z, D.Admissible y) (hX : DifferentiableAt ℝ D.X z)
    (v w : SpatialPoint) :
    lieDerivative D.G D.X z v w + 2 * D.u z * D.tensor z v w = 0 := by
  let c := interiorSmoothCoordinateChart (D.j z)
  let f := c.chart ∘ D.j
  have hp : D.j z ∈ c.chart.source :=
    mem_interiorSmoothCoordinateChart_source (P.inside _)
  have hq : ∀ᶠ y in 𝓝 z, D.j y ∈ c.chart.source :=
    h.self_of_nhds.1.continuousAt.eventually (c.chart.open_source.mem_nhds hp)
  have ht : f z ∈ c.chart.target := c.chart.map_source hp
  have hs {y : M} (h' : y ∈ c.chart.source) : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞ c.chart y :=
    c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds h')
  have hf : ContDiffAt ℝ ∞ f z :=
    contMDiffAt_iff_contDiffAt.mp ((hs hp).comp _ h.self_of_nhds.1)
  have hd (y) (hy : D.Admissible y) (hj : D.j y ∈ c.chart.source) (u) :
      fderiv ℝ f y u = push c (D.j y) (D.J y u) := D.one_deriv hy (hs hj) u
  have hG : ∀ᶠ y in 𝓝 z, ∀ a b, D.G y a b =
      S.metric c (f y) (fderiv ℝ f y a) (fderiv ℝ f y b) := by
    filter_upwards [h,hq] with y hy hj
    intro a b
    rw [hd y hy hj,hd y hy hj,hy.2.2.2.2]
    exact (push_metric c S.g hj _ _).symm
  have he : ∀ᶠ y in 𝓝 z, fderiv ℝ f y (D.X y) = S.shift c (f y) := by
    filter_upwards [h,hq] with y hy hj
    rw [hd y hy hj,hy.2.2.2.1,Slice.shift,SmoothCoordinateChart.vectorInCoordinates]
    unfold f
    rw [Function.comp_apply,c.chart.left_inv hj]
    rfl
  rw [Change.lie_pull hf (g := S.metric c)
    ((form_smooth c S.g ht).differentiableAt (by simp)) hX
    ((coord_smooth c S.regular ht).differentiableAt (by simp)) hG he]
  have hu : S.lapseC c (f z) = D.u z := by
    rw [Slice.lapseC,Function.comp_apply,show f z = c.chart (D.j z) from rfl,
      c.chart.left_inv hp,h.self_of_nhds.2.2.1]
  have hk : S.curvature c (f z) (fderiv ℝ f z v) (fderiv ℝ f z w) = D.tensor z v w := by
    rw [hd z h.self_of_nhds hp,hd z h.self_of_nhds hp]
    exact push_second c S hp _ _
  rw [← hu,← hk]
  exact S.stationary_chart c ht _ _

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
