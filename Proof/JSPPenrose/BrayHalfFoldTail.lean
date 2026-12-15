import JSPPenrose.BrayHalfFoldEnd
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfFoldTailMeas : MeasurableSpace M := borel M
local instance BrayHalfFoldTailBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfFoldTailDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfFoldTailDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)

open FixedProfileJet.Exterior
variable {c : SmoothCoordinateChart M} {r R T S a : ℝ} {θ : M → ℝ} {x : SpatialPoint} {i : Fin 3}


structure Tail (U : Set M) (c : SmoothCoordinateChart M) (r : ℝ) : Prop where
  positive : 0 < r
  inside : chartOuterTail c r ⊆ U
  proper : ∀ p ∉ c.chart.source, ∀ᶠ y in 𝓝 p, y ∉ chartOuterTail c r
  target : ∀ x : SpatialPoint, r < ‖x‖ → x ∈ c.chart.target
  compact : ∀ t : ℝ, IsCompact (closure U \ chartOuterTail c t)

theorem Tail.mono (h : Tail U c r) (hr : r ≤ R) : Tail U c R :=
  ⟨h.positive.trans_le hr,(tail_mono c hr).trans h.inside,fun p hp =>
    (h.proper p hp).mono fun _ hy hh => hy (tail_mono c hr hh),
    fun _ hx => h.target _ (hr.trans_lt hx),h.compact⟩

theorem Tail.portal [T2Space M] [SigmaCompactSpace M] (h : Tail U c r) (s : Bool) :
    Nonempty (Portal (A.endChart s c) r) :=
  A.end_portal s h.positive h.inside h.proper h.target

theorem Tail.lift (h : Tail U c r) (s : Bool) (hx : r < ‖x‖) :
    x ∈ (A.endChart s c).chart.target :=
  A.end_target s h.inside h.target hx

theorem end_disjoint (h : Tail U c r) :
    Disjoint (chartOuterTail (A.endChart false c) r)
      (chartOuterTail (A.endChart true c) r) := by
  rw [A.tail_eq _ h.inside,A.tail_eq _ h.inside]
  exact A.slice_disjoint _

theorem end_compact (h : Tail U c r) (ht : r ≤ T) (hs : r ≤ S) :
    IsCompact (chartOuterTail (A.endChart false c) T ∪
      chartOuterTail (A.endChart true c) S)ᶜ := by
  have hc : IsCompact (A.folded ⁻¹' (chartOuterTail c (max T S))ᶜ) :=
    A.compact_pull (h.compact _)
  apply hc.of_isClosed_subset ((tail_open _ _).union (tail_open _ _)).isClosed_compl
  rw [A.tail_eq _ (h.mono ht).inside,A.tail_eq _ (h.mono hs).inside]
  intro z hz hq
  have hu := h.inside (tail_mono c (ht.trans (le_max_left T S)) hq)
  rcases A.both z with h₁|h₂
  · exact hz (Or.inl ⟨(A.half_mem h₁).mpr hu,tail_mono c (le_max_left _ _) hq⟩)
  exact hz (Or.inr ⟨(A.half_mem h₂).mpr hu,tail_mono c (le_max_right _ _) hq⟩)

theorem Tail.ball_open (h : Tail U c r) (ht : r < T) : IsOpen (ballSide c T) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  by_cases hs : p ∈ c.chart.source
  · filter_upwards [(c.chart.continuousAt hs).norm.eventually_lt_const (hp hs)] with y hy _
    exact hy
  filter_upwards [h.proper p hs] with y hy hq
  exact lt_of_le_of_lt (le_of_not_gt (fun hh => hy ⟨hq,hh⟩)) ht

theorem Tail.slab_open (h : Tail U c r) (ht : r < T) (i : Fin 3) : IsOpen (slab c T i) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  by_cases hs : p ∈ c.chart.source
  · have hc : ContinuousAt (fun x => c.chart x i) p :=
      (Axis.normal i).continuous.continuousAt.comp (c.chart.continuousAt hs)
    filter_upwards [hc.abs.eventually_lt_const (hp hs)] with y hy _
    exact hy
  filter_upwards [h.proper p hs] with y hy hq
  have hh : ‖c.chart y‖ ≤ r := le_of_not_gt fun hh => hy ⟨hq,hh⟩
  have hl : |c.chart y i| ≤ ‖c.chart y‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (c.chart y) i
  exact hl.trans_lt (hh.trans_lt ht)

theorem Tail.cube_open (h : Tail U c r) (ht : r < T) : IsOpen (cube c T) := by
  rw [cube_eq]
  exact (h.slab_open ht _).inter ((h.slab_open ht _).inter (h.slab_open ht _))

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
