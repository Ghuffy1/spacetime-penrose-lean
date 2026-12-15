import JSPPenrose.TaperedLengthBounds
import JSPPenrose.JoinedSheetBudget
import JSPPenrose.TraceBudgetReduction

/-! A band with strict trace slack. Compact support and the exterior metric comparison can use the zero-cost projection of this certificate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M} {c : SmoothCoordinateChart M}
    {f : M → ℝ} {p : M}



open Exterior RestCorrection
variable {F G Z : SmoothInitialData M} {A B : Set M}


variable {H U C L E : Set M} {s k Δ δ ε a : ℝ}
variable {H' U' C' L' E' B' : Set M} {δ' b : ℝ}

structure BudgetBand (data F : SmoothInitialData M) (s k a ε : ℝ) (H C B : Set M) : Prop where
  control : BandControl data F s k 0 ε H C B
  slack : ∀ p ∈ C, TraceSlack F a p

theorem BudgetBand.empty (data : SmoothInitialData M) (s k a ε : ℝ) (H : Set M) :
    BudgetBand data data s k a ε H ∅ ∅ :=
  ⟨BandControl.empty _ _ _ _ _ _,fun _ hp => (notMem_empty _ hp).elim⟩

theorem TraceSlack.zero_cost (h : TraceSlack F a p) (ha : 0 ≤ a) :
    MarginTrace F 0 p := by
  have hh := h.margin ha
  exact ⟨hh,by rw [zero_mul]; positivity⟩

theorem SearchBand.slack (h : SearchBand data F s k Δ δ H U C L E)
    (hc : BudgetBand data F s k a ε H C B)
    (hm : TraceBudget data a) (hp : p ∈ closure U) : TraceSlack F a p := by
  rcases h.closed_cover hp with hx|hx
  · exact hc.slack p hx
  exact (hm.2 p).transfer (h.unchanged p hx)

theorem JoinedOn.slack (h : JoinedOn data F G Z B B')
    (h₁ : SearchBand data F s b Δ δ H U C L E) (h₂ : SearchBand data G (-s) k Δ δ' H' U' C' L' E')
    (hc : BudgetBand data F s b a ε H C B) (hc' : BudgetBand data G (-s) k a ε H' C' B')
    (hm : TraceBudget data a) (hp : p ∈ closure (U ∩ U')) : TraceSlack Z a p := by
  by_cases hh : p ∈ B ∪ B'
  · rcases hh with hx|hx
    · exact (h₁.slack hc hm (closure_mono inter_subset_left hp)).transfer (h.left p hx)
    exact (h₂.slack hc' hm (closure_mono inter_subset_right hp)).transfer (h.right p hx)
  exact (hm.2 p).transfer (h.off p hh)

theorem TraceAllowance.budget {b : ℝ} (h : TraceAllowance data a)
    (hm : ∀ p, 0 < constraintMargin data p) (hb : 0 < b) (ha : b ≤ a) :
    TraceBudget data b := by
  refine ⟨hb,fun p => ?_⟩
  unfold TraceSlack traceValue
  exact ((mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans (h.2 p)).trans_lt
    (by linarith only [hm p])

end JSPPenrose.FixedProfileJet.ExhaustionData
