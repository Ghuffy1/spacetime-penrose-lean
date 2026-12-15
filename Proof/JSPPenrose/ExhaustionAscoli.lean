import JSPPenrose.PhysicalExhaustion

/-! Local compactness with eventual control of the oscillation. No continuity outside the moving domains is needed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise


open TopologicalSpace
variable {X E : Type*} [TopologicalSpace X] [SeparableSpace X] [MetricSpace E] [ProperSpace E]

theorem subsequence_of_local_oscillation (f : ℕ → X → E)
    (bd : ∀ p, ∃ K : Set E, IsCompact K ∧ ∀ᶠ n in atTop, f n p ∈ K)
    (osc : ∀ p, ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 p, ∀ᶠ n in atTop,
      ∀ q ∈ V, dist (f n q) (f n p) < ε) :
    ∃ g : X → E, Continuous g ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformly (f ∘ φ) g atTop := by
  classical
  obtain ⟨D,hD,dense⟩ := exists_countable_dense X
  let : Countable D := hD.to_subtype
  have all (p : D) : ∃ K : Set E, IsCompact K ∧ ∀ n, f n p ∈ K := by
    obtain ⟨K,hK,h⟩ := bd p
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    refine ⟨K ∪ (fun n => f n p) '' Iio N,hK.union
      ((finite_Iio _).image _).isCompact,fun n => ?_⟩
    rcases le_or_gt N n with e|e
    · exact Or.inl (hN n e)
    exact Or.inr ⟨n,e,rfl⟩
  choose K hK inside using all
  obtain ⟨z,_,φ,hφ,lim⟩ := (isCompact_pi_infinite hK).tendsto_subseq
    (x := fun n (p : D) => f n p) (fun n p => inside p n)
  let u := f ∘ φ
  have varies (p : X) (ε : ℝ) (he : 0 < ε) : ∃ V ∈ 𝓝 p, ∀ᶠ n in atTop,
      ∀ q ∈ V, dist (u n q) (u n p) < ε := by
    obtain ⟨V,hV,h⟩ := osc p ε he
    exact ⟨V,hV,hφ.tendsto_atTop.eventually h⟩
  have conv (p : X) : ∃ v : E, Tendsto (fun n => u n p) atTop (𝓝 v) := by
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff'.mpr ?_
    intro ε he
    obtain ⟨V,hV,var⟩ := varies p (ε/4) (by positivity)
    obtain ⟨x,hx,hxV⟩ := dense.inter_nhds_nonempty hV
    let y : D := ⟨x,hx⟩
    have xy : Tendsto (fun n => u n x) atTop (𝓝 (z y)) := tendsto_pi_nhds.mp lim y
    obtain ⟨N,hN⟩ := eventually_atTop.mp (var.and (Metric.tendsto_nhds.mp xy (ε/4) (by positivity)))
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨v₁,d₁⟩ := hN n hn
    obtain ⟨v₂,d₂⟩ := hN N le_rfl
    refine (dist_triangle4 (u n p) (u n x) (u N x) (u N p)).trans_lt ?_
    rw [dist_comm (u n p)]
    have hh := dist_triangle (u n x) (z y) (u N x)
    rw [dist_comm (z y)] at hh
    linarith [v₁ x hxV,v₂ x hxV]
  choose g hg using conv
  have varies' (p : X) (ε : ℝ) (he : 0 < ε) : ∃ V ∈ 𝓝 p, (∀ q ∈ V, dist (g q) (g p) ≤ ε) ∧
      ∀ᶠ n in atTop, ∀ q ∈ V, dist (u n q) (u n p) < ε := by
    obtain ⟨V,hV,h⟩ := varies p ε he
    exact ⟨V,hV,fun q hq => le_of_tendsto ((hg q).dist (hg p)) (h.mono
      (fun _ hn => (hn q hq).le)),h⟩
  refine ⟨g,continuous_iff_continuousAt.mpr ?_,φ,hφ,Metric.tendstoLocallyUniformly_iff.mpr ?_⟩
  · intro p
    apply Metric.continuousAt_iff'.mpr
    intro ε he
    obtain ⟨V,hV,v,_⟩ := varies' p (ε/2) (by positivity)
    filter_upwards [hV] with q hq
    exact lt_of_le_of_lt (v q hq) (by linarith)
  intro ε he p
  obtain ⟨V,hV,v,h⟩ := varies' p (ε/3) (by positivity)
  refine ⟨V,hV,?_⟩
  filter_upwards [h,Metric.tendsto_nhds.mp (hg p) (ε/3) (by positivity)] with n hn dn
  intro q hq
  refine (dist_triangle4 (g q) (g p) (u n p) (u n q)).trans_lt ?_
  rw [dist_comm (g p) (u n p),dist_comm (u n p) (u n q)]
  linarith [v q hq,hn q hq]

end JSPPenrose.FixedProfileJet.ExhaustionData
