import JSPPenrose.AMOuterTests

/-! Dilation by coordinate balls cut off at the rim preserves a relaxed expansion inequality. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


def dilate (A : Set SpatialPoint) (w : SpatialPoint → ℝ) (d : ℝ) :=
  {y | ∃ x ∈ A, y ∈ closedBall x (d * w x)}

theorem dilate_compact (ha : IsCompact A) (hw : Continuous w)
    (hk : IsCompact K) (hb : Within A w d K) : IsCompact (dilate A w d) := by
  let S := (A ×ˢ K) ∩ {p : SpatialPoint × SpatialPoint | dist p.2 p.1 ≤ d * w p.1}
  have hc : IsCompact S := (ha.prod hk).inter_right (isClosed_le (by fun_prop) (by fun_prop))
  have he : dilate A w d = Prod.snd '' S := by
    ext y
    constructor
    · rintro ⟨x,hx,hy⟩
      exact ⟨(x,y),⟨⟨hx,hb x hx hy⟩,mem_closedBall.mp hy⟩,rfl⟩
    rintro ⟨⟨x,z⟩,⟨⟨hx,_⟩,hy⟩,rfl⟩
    exact ⟨x,hx,mem_closedBall.mpr hy⟩
  rw [he]
  exact hc.image continuous_snd

/-- Expansion transfer across tangent balls yields a new weak subsolution,
without any assumption on the regularity of the original boundary. -/
theorem dilate_expansion (hb : ExpansionBound data s l D) (hl : l ≤ k)
    (hc : closedBall a R ⊆ c.chart.target) (hd : 0 < d)
    (ht : ∀ x ∈ ball a R, ∀ y : SpatialPoint, dist y x = d * SupportGap.weight a R x →
      ∀ φ : SpatialPoint → ℝ, ContDiffAt ℝ 2 φ y → grad φ y ≠ 0 → k ≤ chartExpansion data c s φ y →
        ∃ F : SpatialPoint → SpatialPoint, F x = y ∧ ContinuousAt F x ∧
          (∀ᶠ z in 𝓝 x, F z ∈ closedBall z (d * SupportGap.weight a R z)) ∧
          ContDiffAt ℝ 2 (φ ∘ F) x ∧ grad (φ ∘ F) x ≠ 0 ∧ l < chartExpansion data c s (φ ∘ F) x)
    (hu : Within (core c a R D) (SupportGap.weight a R) d c.chart.target) :
    ExpansionBound data s k (D ∪ c.chart.symm '' dilate (core c a R D) (SupportGap.weight a R) d) := by
  let L := dilate (core c a R D) (SupportGap.weight a R) d
  let U := D ∪ c.chart.symm '' L
  intro e w hw hp
  suffices h : BoundAt data s k U (e.chart.symm w) from h e w hw rfl
  by_cases h : e.chart.symm w ∈ D
  · exact ((hb.mono_level hl).point h).enlarge (Eventually.of_forall fun _ => Or.inl)
  obtain ⟨y,⟨x,hx,hy⟩,he⟩ := hp.resolve_left h
  rw [← he] at h ⊢
  have hyc := hu x hx hy
  have hxy : x ≠ y := fun h' => h (h' ▸ hx.2)
  have hdist := mem_closedBall.mp hy
  have hpos := (dist_pos.mpr hxy.symm).trans_le hdist
  have hx' := inside_of_weight hx.1 (pos_of_mul_pos_right hpos hd.le)
  refine boundAt_of_chart hyc ?_
  intro φ hφ hv hz hs
  have hφx : ∀ᶠ z in 𝓝 y, z ∈ closedBall x (d * SupportGap.weight a R x) → φ z ≤ 0 :=
    hs.mono fun z hz' hu' => hz' (.inr ⟨z,⟨x,hx,hu'⟩,rfl⟩)
  have hcontact : dist y x = d * SupportGap.weight a R x := by
    apply hdist.eq_of_not_lt
    intro hh
    have hm : IsLocalMax φ y := by
      filter_upwards [hφx,isOpen_ball.mem_nhds (mem_ball.mpr hh)] with z h1 h2
      exact (h1 (ball_subset_closedBall h2)).trans_eq hz.symm
    apply hv
    funext i
    change fderiv ℝ φ y (spatialDirection i) = 0
    rw [hm.fderiv_eq_zero]
    rfl
  by_contra! hbad
  obtain ⟨F,hF,hF',hF'',ht',hv',he'⟩ := ht x hx' y hcontact φ hφ hv hbad.le
  apply he'.not_ge
  apply hb c x (hc hx.1) hx.2 _ ht' hv' (by rw [Function.comp_apply,hF,hz])
  have hFt : Tendsto F (𝓝 x) (𝓝 y) := hF ▸ hF'.tendsto
  filter_upwards [isOpen_ball.mem_nhds hx',hFt.eventually hs,hF''] with z hz' hs' hFz hD
  exact hs' (.inr ⟨F z,⟨z,⟨ball_subset_closedBall hz',hD⟩,hFz⟩,rfl⟩)

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
