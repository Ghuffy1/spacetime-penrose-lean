import JSPPenrose.BrayHalfSeam
import JSPPenrose.BrayHalfTerminal
import JSPPenrose.BrayHalfTailGain
import JSPPenrose.RestRadialBarrier

/-! The half of a reflection double has one controlled end. The properties
of this chart are independent of the subsequent conformal changes. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfEndMeas : MeasurableSpace M := borel M
local instance BrayHalfEndBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


structure EndOfHalf (Ω : Set M) (c : SmoothCoordinateChart M) : Prop where
  tail : ∃ r : ℝ, chartOuterTail c r ⊆ Ω
  compact : ∀ r : ℝ, IsCompact (closure Ω \ chartOuterTail c r)
  proper : ∃ r : ℝ, ∀ x ∉ c.chart.source, ∀ᶠ y in 𝓝 x, y ∉ chartOuterTail c r
  target : ∃ r : ℝ, ∀ y : SpatialPoint, r < ‖y‖ → y ∈ c.chart.target

omit [T2Space M] in
theorem tail_open (c : SmoothCoordinateChart M) (r : ℝ) : IsOpen (chartOuterTail c r) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx,h⟩
  filter_upwards [c.chart.open_source.mem_nhds hx,(c.chart.continuousAt hx).norm.eventually_const_lt h]
    with y hy h'
  exact ⟨hy,h'⟩

omit [T2Space M] in
theorem tail_mono (c : SmoothCoordinateChart M) (h : r ≤ R) :
    chartOuterTail c R ⊆ chartOuterTail c r :=
  fun _ hx => ⟨hx.1,h.trans_lt hx.2⟩

theorem sigma (h : PreparedHeightGeometry D c b r R q) : SigmaCompactSpace M := by
  refine ⟨fun m : ℕ => twoEndTruncation c b m m,
    fun _ => isCompact_twoEndTruncation_of_one_cut c b h.initial h.first_exterior h.second_exterior,
    eq_univ_of_forall ?_⟩
  intro x
  obtain ⟨m,hm⟩ := exists_nat_ge (max ‖c.chart x‖ ‖b.chart x‖)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hm
  exact mem_iUnion.mpr ⟨m,fun e => e.elim (fun h => h₁.not_gt h.2) (fun h => h₂.not_gt h.2)⟩

theorem of_half {J : SheetReflection D} {S : ClosedSurface M}
    (h : PreparedHeightGeometry D c b r R q) (hs : SmoothHalf J Ω S c) (hex : J.Exchanges c b) :
    EndOfHalf Ω c := by
  obtain ⟨t,ht⟩ := hs.tail
  have htail : chartOuterTail c t ⊆ Ω := by
    rintro x ⟨hx,hy⟩
    simpa only [c.chart.left_inv hx] using ht (c.chart x) hy
  refine ⟨⟨t,htail⟩,?_,⟨r,?_⟩,⟨r,fun y hy => h.first_exterior (le_of_lt hy)⟩⟩
  · intro a
    have hc : IsCompact (twoEndTruncation c b a t) :=
      isCompact_twoEndTruncation_of_one_cut c b h.initial h.first_exterior h.second_exterior
    apply hc.of_isClosed_subset (isClosed_closure.sdiff (tail_open c a))
    rintro x ⟨hx,hn⟩ (h'|h')
    · exact hn h'
    have hm := htail ((J.tail_exchange (J.exchange_reverse hex) t x).mpr h')
    exact opposite_closure hs hm (by rwa [J.twice])
  · intro x hx
    by_cases hb : x ∈ b.chart.source
    · filter_upwards [b.chart.open_source.mem_nhds hb] with y hy he
      exact disjoint_left.mp h.disjoint he.1 hy
    have he := h.core (show x ∈ (c.chart.source ∪ b.chart.source)ᶜ from not_or.mpr ⟨hx,hb⟩)
    filter_upwards [mem_interior_iff_mem_nhds.mp he] with y hy h'
    exact hy (Or.inl h')

theorem of_minimal {S : ClosedSurface M} {E : ℝ} (h : MinimalHalf D Ω S c b E) :
    EndOfHalf Ω c := by
  obtain ⟨_,_,_,_,hg⟩ := h.geometry
  obtain ⟨J,hex,hs⟩ := h.symmetry
  exact of_half hg hs hex

theorem initial_bound {S : ClosedSurface M} {E : ℝ} (h : MinimalHalf D Ω S c b E) :
    halfArea D Ω ≤ area D Ω (fun _ => 1) := by
  obtain ⟨_,_,_,_,hg⟩ := h.geometry
  let : SigmaCompactSpace M := sigma hg
  obtain ⟨J,_,hs⟩ := h.symmetry
  have hc : IsCompact (frontier Ω) := by rw [hs.boundary]; exact S.isCompact
  exact initial D hg.interior (transition_exists hc)

end Diffuse

end JSPPenrose.BrayHalf

