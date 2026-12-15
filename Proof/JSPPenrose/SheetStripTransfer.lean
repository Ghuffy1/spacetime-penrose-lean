import JSPPenrose.SheetStrip
import JSPPenrose.BudgetBand

/-! Passing the metric and reflection estimates to a data set agreeing on the collar. -/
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

variable {U F V K O U' V' F' : Set M} {C κ d : ℝ}
    {altered : SmoothInitialData M} {r : ℝ} {e : OpenPartialHomeomorph M (ℝ × S)}

variable (L : SheetStrip data altered U F V C κ S)

variable {Z : SmoothInitialData M}
omit [IsManifold (𝓡 2) ∞ S]

theorem stripNorm_same_sq {g : ℝ × S → M} (h : SameNear Z altered (g x)) (v : ℝ × SurfacePoint) :
    stripNorm Z g x v ^ 2 = stripNorm altered g x v ^ 2 := by
  unfold stripNorm
  rw [Z.tangentNorm_sq,altered.tangentNorm_sq,h.metric.self_of_nhds]

def SheetStrip.transfer (h : ∀ p ∈ V, SameNear Z altered p) :
    SheetStrip data Z U F V C κ S := by
  refine { L with agreement := ?_, attached := ?_, original := ?_ }
  · intro p hp ht
    have hh : ContinuousAt (stripTurn L.e) p :=
      stripTurn_continuous L.e hp (by rw [turn_fixed ht]; exact L.e.map_source hp)
    have hh' : stripTurn L.e p ∈ L.e.source := by rw [stripTurn_fixed _ hp ht]; exact hp
    filter_upwards [L.agreement p hp ht,L.e.open_source.eventually_mem hp,
      hh.eventually (L.e.open_source.eventually_mem hh')] with q ha hq hq'
    have hv := h _ (L.location hq)
    refine ⟨hv.tensor.self_of_nhds.trans ha.1,fun v w => ?_⟩
    rw [hv.metric.self_of_nhds,(h _ (L.location hq')).metric.self_of_nhds]
    exact ha.2 v w
  · intro x hx v
    rw [stripNorm_same_sq (h _ (L.location (L.e.map_target (L.attached_box hx))))]
    exact L.attached x hx v
  intro x hx v
  rw [stripNorm_same_sq (h _ (L.location (L.e.map_target (L.outer_box hx))))]
  exact L.original x hx v

end JSPPenrose.FixedProfileJet.ExhaustionData
