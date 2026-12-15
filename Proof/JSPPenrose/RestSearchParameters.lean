import JSPPenrose.RestSignedSearch

/-! Choose one interval for both barrier signs and all constant trace shifts before taking the full regions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {m : ℝ} [T2Space M]

variable {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
  {σ : HorizonSign} {a : ℝ} {U A H K : Set M}

variable {μ b l : ℝ}

structure SearchParameters (data : SmoothInitialData M)
    (B : ConnectedComponents (BoundaryPoint M) → HorizonSign)
    (f : M → ℝ) (K : Set M) (a μ : ℝ) : Prop where
  core : SearchCore data K a μ
  height : BoundaryHeight data f
  interval : ∀ σ, ∀ p ∈ assigned σ B, lev data σ f p < -a

theorem RestExterior.search_parameters [ConnectedSpace M] (h : RestExterior data e m) :
    ∃ r > e.radius, ∃ B f a μ, SearchParameters data B f (e.outerTail r)ᶜ a μ := by
  obtain ⟨r,hr,w,u,hc⟩ := h.search_core
  obtain ⟨B,hB⟩ := h.trapped
  obtain ⟨f,hf⟩ := boundary_height data
  obtain ⟨b,hb,hf'⟩ := hf.threshold .future hB
  obtain ⟨l,hl,hp⟩ := hf.threshold .past hB
  let a := min w (min b l)
  have ha : 0 < a := lt_min hc.width (lt_min hb hl)
  have hw : a ≤ w := min_le_left _ _
  refine ⟨r,hr,B,f,a,u,⟨hc.compact,hc.boundary,ha,hc.margin,
    fun σ c h' => hc.shifted σ c (h'.trans hw),hc.confine⟩,hf,?_⟩
  intro σ p ht
  cases σ
  · exact (hf' p ht).trans_le (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _)))
  · exact (hp p ht).trans_le (neg_le_neg ((min_le_right _ _).trans (min_le_right _ _)))

theorem SearchParameters.seed (h : SearchParameters data B f K a μ)
    (σ : HorizonSign) (hu : IsOpen U) (hb : assigned σ B ⊆ U) :
    ∃ L : Set M, IsCompact L ∧ L ⊆ U ∧ assigned σ B ⊆ interior L ∧
      SearchWall data σ.factor (-a) L :=
  h.height.wall (h.interval σ) hu hb

end JSPPenrose.FixedProfileJet.ExhaustionData
