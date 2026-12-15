import JSPPenrose.AMOuterMinExtremes
import JSPPenrose.AMOuterMinPanels

/-! High and low sampled heights occur on every neighborhood of an appropriate phase point. -/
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

open Curvature Curvature.Pinning
variable {x y : SpatialPoint} {r A R : ℝ} {n : ℕ}

theorem coordinate_nhds (hy : y ∈ c.chart.target) (hR : 0 < R) :
    c.chart.source ∩ c.chart ⁻¹' ball y R ∈ 𝓝 (c.chart.symm y) := by
  have hc := c.chart.map_target hy
  refine inter_mem (c.chart.open_source.mem_nhds hc)
    ((c.chart.continuousAt hc).preimage_mem_nhds ?_)
  rw [c.chart.right_inv hy]; exact ball_mem_nhds _ hR

theorem Domain.high (h : Domain D K c x r) (hE : MeasurableSet E)
    (hy : y ∈ closedBall x r) (hp : c.chart.symm y ∈ phase D E) (hR : 0 < R) (A : ℝ) :
    ∃ d > (0:ℝ), ∀ {ε n} (s : Sample D K c x r A E ε n), ε ≤ d →
      ∃ z ∈ ball y R, s.z + 2 < s.field z := by
  obtain ⟨d,hd,H⟩ := phase_detect hE h.compact hE hp (h.core _ hy)
    (coordinate_nhds (h.chart hy) hR)
  refine ⟨min d (1/12),by positivity,?_⟩
  intro ε n s he
  obtain ⟨he₀,he₁⟩ := le_min_iff.mp he
  obtain ⟨q,hq,hqE,hmiss⟩ := H _ (ramp_admissible _ s.approx.smooth)
    (s.approx.error.trans he₀)
  rw [miss,mark,indicator_of_mem hqE,Function.comp_apply] at hmiss
  refine ⟨c.chart q,hq.2,?_⟩
  rw [Sample.field,Function.comp_apply,c.chart.left_inv hq.1]
  exact high_tail s.approx.scale (s.approx.thin.trans he₁) (s.approx.center.trans he₁) hmiss

theorem Domain.low (h : Domain D K c x r) (hE : MeasurableSet E)
    (hy : y ∈ closedBall x r) (hp : c.chart.symm y ∈ phase D Eᶜ) (hR : 0 < R) (A : ℝ) :
    ∃ d > (0:ℝ), ∀ {ε n} (s : Sample D K c x r A E ε n), ε ≤ d →
      ∃ z ∈ ball y R, s.field z < s.z - 2 := by
  obtain ⟨d,hd,H⟩ := phase_detect hE h.compact hE.compl hp (h.core _ hy)
    (coordinate_nhds (h.chart hy) hR)
  refine ⟨min d (1/12),by positivity,?_⟩
  intro ε n s he
  obtain ⟨he₀,he₁⟩ := le_min_iff.mp he
  obtain ⟨q,hq,hqE,hmiss⟩ := H _ (ramp_admissible _ s.approx.smooth)
    (s.approx.error.trans he₀)
  rw [miss,mark,indicator_of_notMem (show q ∉ E from hqE),Function.comp_apply] at hmiss
  refine ⟨c.chart q,hq.2,?_⟩
  rw [Sample.field,Function.comp_apply,c.chart.left_inv hq.1]
  exact low_tail s.approx.scale (s.approx.thin.trans he₁) (s.approx.center.trans he₁) hmiss

theorem Domain.crossing (h : Domain D K c x r)
    (hy : y ∈ closedBall x (r/2)) (hR : R ≤ r/2)
    (s : Sample D K c x r A E ε n)
    (h₁ : ∃ z ∈ ball y R, s.field z < s.z - 2)
    (h₂ : ∃ z ∈ ball y R, s.z + 2 < s.field z) :
    ∀ t ∈ Icc (0:ℝ) 1, ∃ z ∈ ball y R, z ∈ s.level t := by
  have hc : ContinuousOn s.field (ball y R) := by
    intro z hz
    have hz' : z ∈ closedBall x r := by
      rw [mem_closedBall]
      linarith only [dist_triangle z y x,mem_ball.mp hz,mem_closedBall.mp hy,hR]
    exact (s.germ h hz').smooth.continuousAt.continuousWithinAt
  obtain ⟨z,hz,hlo⟩ := h₁
  obtain ⟨v,hv,hhi⟩ := h₂
  intro t ht
  exact (convex_ball y R).isPreconnected.intermediate_value hz hv hc
    (show s.z+t ∈ Icc (s.field z) (s.field v) by constructor <;> linarith [ht.1,ht.2])

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
