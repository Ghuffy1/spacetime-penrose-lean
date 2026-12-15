import JSPPenrose.AMOuterMinTails
import JSPPenrose.AMOuterPinTube

/-! Sampling tolerance for levels and complementary large heights on an entire chart ball. -/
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
variable {x y : SpatialPoint} {r A R ρ : ℝ} {n : ℕ}

def GoodAt (s : Sample D K c x r A E ε n) (ρ : ℝ) (y : SpatialPoint) :=
  MiddleFree s.field s.z ρ y ∧ (c.chart.symm y ∈ surface D E →
    ∀ t ∈ Icc (0:ℝ) 1, ∃ z ∈ ball y ρ, z ∈ s.level t)

def Good (s : Sample D K c x r A E ε n) (ρ : ℝ) :=
  ∀ y ∈ closedBall x (r/2), GoodAt s ρ y

theorem Domain.good_at (h : Domain D K c x r) (hE : MeasurableSet E)
    (hy : y ∈ closedBall x (r/2)) (hρ : 0 < ρ) (A : ℝ) :
    ∃ d > (0:ℝ), ∀ᶠ z in 𝓝 y, ∀ {ε n} (s : Sample D K c x r A E ε n), ε ≤ d →
      GoodAt s ρ z := by
  let R := min (ρ/2) (r/2)
  have hp := h.pos
  have hr : 0 < R := by unfold R; positivity
  have hy' := closedBall_subset_closedBall (half_le_self hp.le) hy
  have hb : ∀ᶠ z in 𝓝 y, ball y R ⊆ ball z ρ := by
    filter_upwards [ball_mem_nhds y (half_pos hρ)] with z hz v hv
    rw [mem_ball]
    linarith only [dist_triangle_right v z y,mem_ball.mp hz,mem_ball.mp hv,
      show R ≤ ρ/2 from min_le_left _ _]
  by_cases hs : c.chart.symm y ∈ surface D E
  · obtain ⟨d,hd,hh⟩ := h.high hE hy' hs.1 hr A
    obtain ⟨b,hb',hl⟩ := h.low hE hy' hs.2 hr A
    refine ⟨min d b,lt_min hd hb',?_⟩
    filter_upwards [hb] with z hz ε n s he
    have high := hh s (le_min_iff.mp he).1
    obtain ⟨v,hv,hv'⟩ := high
    refine ⟨⟨v,hz hv,lt_abs.mpr (.inl (by linarith only [hv']))⟩,?_⟩
    intro _ t ht
    obtain ⟨w,hw,hh'⟩ := h.crossing hy (min_le_right _ _) s (hl s (le_min_iff.mp he).2)
      ⟨v,hv,hv'⟩ t ht
    exact ⟨w,hz hw,hh'⟩
  have hn : ∀ᶠ z in 𝓝 y, c.chart.symm z ∉ surface D E :=
    (c.chart.continuousAt_symm (h.chart hy')).eventually
      ((surface_closed D E).isOpen_compl.mem_nhds hs)
  rcases phase_or D hE (c.chart.symm y) with he|he
  · obtain ⟨d,hd,hh⟩ := h.high hE hy' he hr A
    refine ⟨d,hd,?_⟩
    filter_upwards [hb,hn] with z hz hn' ε n s he'
    obtain ⟨v,hv,hv'⟩ := hh s he'
    exact ⟨⟨v,hz hv,lt_abs.mpr (.inl (by linarith only [hv']))⟩,fun h => (hn' h).elim⟩
  · obtain ⟨d,hd,hh⟩ := h.low hE hy' he hr A
    refine ⟨d,hd,?_⟩
    filter_upwards [hb,hn] with z hz hn' ε n s he'
    obtain ⟨v,hv,hv'⟩ := hh s he'
    exact ⟨⟨v,hz hv,lt_abs.mpr (.inr (by linarith only [hv']))⟩,fun h => (hn' h).elim⟩

theorem Domain.threshold (h : Domain D K c x r) (hE : MeasurableSet E)
    (hρ : 0 < ρ) (A : ℝ) :
    ∃ d > (0:ℝ), ∀ {ε n} (s : Sample D K c x r A E ε n), ε ≤ d → Good s ρ := by
  classical
  let B := closedBall x (r/2)
  choose d hd H using fun y : B => h.good_at hE y.2 hρ A
  choose U hu ho hx using fun y : B => _root_.mem_nhds_iff.mp (H y)
  obtain ⟨t,hcov⟩ := (isCompact_closedBall x (r/2)).elim_finite_subcover U ho (by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,hx ⟨z,hz⟩⟩)
  obtain ⟨a,ha,hl⟩ := Gradient.finite_positive_lower (fun i : t => d i.1) (fun i => hd i.1)
  refine ⟨a,ha,?_⟩
  intro ε n s he z hz
  obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.mp (hcov hz)
  exact hu i hz' s (he.trans (hl ⟨i,hi⟩))

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
