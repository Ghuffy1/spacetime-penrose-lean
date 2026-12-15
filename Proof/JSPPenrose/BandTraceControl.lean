import JSPPenrose.LocalFieldSelection
import JSPPenrose.SearchEmptyBand
import JSPPenrose.LocalBoundaryIdentity

/-! The closed protected band and the retained set cover the closure of the sheet, including the terminal leaf. -/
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

theorem SearchBand.closed_cover (h : SearchBand data F s k Δ δ H U C L E) :
    closure U ⊆ C ∪ L := by
  refine closure_minimal ?_ (h.closed_band.union h.closed_retained)
  intro z hz
  by_cases hp : z ∈ C
  · exact Or.inl hp
  exact Or.inr (mem_of_mem_nhds (h.beyond z hz hp).1)

def MarginTrace (data : SmoothInitialData M) (a : ℝ) (p : M) : Prop :=
  0 < constraintMargin data p ∧
    a * |data.intrinsicTrace data.secondFundamentalForm p| ≤ constraintMargin data p / 4

def FormError (data F : SmoothInitialData M) (ε : ℝ) (p : M) : Prop :=
  ∀ v : SpatialTangent p, |F.metric.inner p v v - data.metric.inner p v v| ≤
    ε * data.metric.inner p v v

theorem MarginTrace.transfer (h : MarginTrace F a p) (he : SameNear G F p) :
    MarginTrace G a p := by
  unfold MarginTrace
  rw [margin_congr he,he.trace]
  exact h

theorem FormError.transfer (h : FormError data F ε p) (he : SameNear G F p) :
    FormError data G ε p := by
  intro v
  rw [he.metric.self_of_nhds]
  exact h v

theorem formError_identity (data : SmoothInitialData M) (hε : 0 ≤ ε) (p : M) :
    FormError data data ε p := by
  intro v
  rw [sub_self,abs_zero]
  apply mul_nonneg hε
  by_cases hv : v = 0
  · simp [hv]
  exact (data.metric.pos _ _ hv).le

structure BandControl (data F : SmoothInitialData M) (s k a ε : ℝ)
    (H C B : Set M) : Prop where
  compact : IsCompact B
  subset : C ⊆ B
  off : ∀ p ∉ B, SameNear F data p
  margin : ∀ p ∈ C, MarginTrace F a p
  metric : ∀ p ∈ C, p ∉ supportRegion data s k H → FormError data F ε p

theorem BandControl.empty (data : SmoothInitialData M) (s k a ε : ℝ) (H : Set M) :
    BandControl data data s k a ε H ∅ ∅ :=
  ⟨isCompact_empty,empty_subset _,fun p _ => sameNear_refl _ p,
    fun _ h => (notMem_empty _ h).elim,fun _ h => (notMem_empty _ h).elim⟩

theorem SearchBand.margin (h : SearchBand data F s k Δ δ H U C L E)
    (hc : BandControl data F s k a ε H C B)
    (hm : ∀ p, MarginTrace data a p) (hp : p ∈ closure U) :
    MarginTrace F a p := by
  rcases h.closed_cover hp with hx|hx
  · exact hc.margin p hx
  exact (hm p).transfer (h.unchanged p hx)

theorem SearchBand.metric (h : SearchBand data F s k Δ δ H U C L E)
    (hc : BandControl data F s k a ε H C B) (hε : 0 ≤ ε) (hp : p ∈ closure U)
    (hx : p ∉ supportRegion data s k H) :
    FormError data F ε p := by
  rcases h.closed_cover hp with hh|hh
  · exact hc.metric p hh hx
  exact (formError_identity data hε p).transfer (h.unchanged p hh)

end JSPPenrose.FixedProfileJet.ExhaustionData
