module
public import TwoEndStrictHeight
public import JSPPenrose.TwoEndUniformPenalty

/-! Interior and boundary strict height with a single penalty over the entire two-ended exhaustion. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet

open Set Manifold FixedAxisFreezing OuterAtlas
open scoped ContDiff Topology Manifold Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

/-- The same penalty base coefficient works for every scale, capillarity,
homotopy parameter, and pair of sufficiently large radii on the prepared double.
The strict height gap is uniform in the truncation and the two profiles. -/
theorem two_end_uniform_strict_height_for_larger_penalties (c b : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hdis : Disjoint c.chart.source b.chart.source) (r₁ r₂ rate β : ℝ) (hrate : 0<rate)
    (hβ : 0<β) (hβ₁ : β<1) (S : Set M) (hS : IsCompact S) (hsupp : ∀ p∉S, data.secondFundamentalForm p=0)
    (hc : {y : SpatialPoint | r₁≤‖y‖} ⊆ c.chart.target)
    (hb : {y : SpatialPoint | r₂≤‖y‖} ⊆ b.chart.target)
    (hM : ∀ p : M, p∈(𝓡∂ 3).interior M)
    (hcore : (c.chart.source ∪ b.chart.source)ᶜ ⊆ interior (twoEndTruncation c b r₁ r₂))
    (initial : IsCompact (twoEndTruncation c b r₁ r₂))
    (dc : TensorDecay 2 rate (fun x => c.metricInCoordinates data x-1))
    (db : TensorDecay 2 rate (fun x => b.metricInCoordinates data x-1))
    (ρ P₀ P₁ : M → ℝ) (hρ : Continuous ρ) (h₀ : Continuous P₀) (h₁ : Continuous P₁)
    (p₀ : ∀ p, 0<P₀ p) (p₁ : ∀ p, 0<P₁ p)
    (w₀ : ∀ e∈({c,b} : Set (SmoothCoordinateChart M)), ∃ A≥(0:ℝ), ∃ L>(0:ℝ), ∃ r : ℝ,
      ∀ y : SpatialPoint, r<‖y‖ → ρ (e.chart.symm y)≤A*‖y‖^(-(4:ℝ)) ∧ L*‖y‖^(-(4:ℝ))≤P₀ (e.chart.symm y))
    (w₁ : ∀ e∈({c,b} : Set (SmoothCoordinateChart M)), ∃ L>(0:ℝ), ∃ r>(0:ℝ),
      ∀ y : SpatialPoint, r<‖y‖ → L*‖y‖^(-2*β)≤P₁ (e.chart.symm y)) :
    ∃ k>(0:ℝ), ∀ (scale ε : ℝ) (hs : 0<scale), 0<ε →
      ∀ penalty : ℝ → ℝ, Continuous penalty → penalty 0=1 →
      ∃ lower∈Ioo (-ε) 0, ∀ τ>(0:ℝ), ∃ R₀>(0:ℝ), ∀ R≥R₀, ∀ T≥R₀,
      let D := twoEndTruncation c b R T
      ∀ multiplier≥(1:ℝ), ∀ (s δ : ℝ), 0≤s → s<4 → δ≤1/8 →
      ∀ F Z : M → ℝ, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D → ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D →
      (∀ q∈D \ interior D, F q=0 ∧ Z q=0) →
      let d := ProfileHomotopy.dataAt data s
      EqOn (intrinsicFirstTrace d F Z 1 scale hs) (fun q => τ*F q) (interior D) →
      InteriorScalarBalance D d F Z scale s δ τ ε (2*((k*(1+scale))*multiplier)) hs ρ P₀ P₁ penalty →
      let H := truncationHeight data D F Z scale hs
      (∀ q∈D, -ε≤H q) → ∀ q∈D, lower≤H q := by
  obtain ⟨r,hr,k,hk,n,_,hmargin⟩ := two_end_uniform_normal_penalty c b data hdis r₁ r₂ rate β hrate
    hβ hβ₁ S hS hsupp hc hb (fun q _ => hM q) (fun q _ => hM q) hcore initial dc db ρ P₀ P₁ hρ h₀ h₁ p₀ p₁ w₀ w₁
  obtain ⟨_,_,hface⟩ := physical_dataAt_two_outer_heights c b data hdis r₁ r₂ rate β hrate hβ hβ₁
    S hS hsupp hc hb (fun q _ => hM q) (fun q _ => hM q) hcore initial
    (tensorDecay_mono_order (by decide : 1≤2) dc) (tensorDecay_mono_order (by decide : 1≤2) db)
  refine ⟨k,hk,?_⟩
  intro scale ε hs hε penalty hp hp0
  obtain ⟨lower,hl,hband⟩ := uniform_height_band_from_boundary (M:=M) scale ε hs hε penalty hp hp0
  refine ⟨lower,hl,?_⟩
  intro τ hτ
  obtain ⟨t,ht,hout⟩ := hface scale ε τ hs hε hτ
  let R₀ := max (max r t) (max r₁ r₂)
  have hr₀ : r≤R₀ := (le_max_left _ _).trans (le_max_left _ _)
  have ht₀ : t≤R₀ := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨R₀,hr.trans_le hr₀,?_⟩
  intro R hR T hT D multiplier hm s δ hs₀ hs₄ hδ F Z hF hZ hzero d htrace hweak H hfloor
  have Rpos := hr.trans_le (hr₀.trans hR)
  have Tpos := hr.trans_le (hr₀.trans hT)
  have core : (c.chart.source ∪ b.chart.source)ᶜ ⊆ interior D := hcore.trans
    (interior_mono (twoEndTruncation_mono c b
      ((le_max_left _ _).trans ((le_max_right _ _).trans hR))
      ((le_max_right _ _).trans ((le_max_right _ _).trans hT))))
  have hD : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b initial hc hb
  have hu := uniqueMDiffOn_twoEndTruncation c b hdis R T Rpos Tpos core
  have hF₁ := hF.of_le (show (1:ℕ∞ω)≤2 by norm_num)
  have hz (q : M) (hq : q∈D) (hq' : q∉interior D ∩ (𝓡∂ 3).interior M) :=
    hzero q ⟨hq,fun hi => hq' ⟨hi,hM q⟩⟩
  let a := ProfileHomotopy.tensorFactor s
  have ha : |a|≤1 := by rw [abs_of_nonneg (ProfileHomotopy.tensorFactor_nonneg s)]; exact ProfileHomotopy.tensorFactor_le_one _
  have eqn := solves_first_trace_of_prepared_intrinsic_equation D data F Z a scale τ hs hF htrace
  obtain ⟨fc,fb⟩ := hout R (ht₀.trans hR) T (ht₀.trans hT) s F Z 1 (by norm_num) hF₁ hz
    (solves_first_trace_of_intrinsic_equation D d F Z 1 scale τ hs hF htrace)
  have hbase : 0≤k*(1+scale) := by positivity
  have hgrow := le_mul_of_one_le_right hbase hm
  apply hband D data F Z H s δ τ ((k*(1+scale))*multiplier) hs₀ hs₄ hδ hτ (hbase.trans hgrow) hD hF hZ
    (fun q hq hn => (hz q hq hn).1) ρ P₀ P₁ hρ h₀ h₁ (fun q _ => ⟨(p₀ q).le,(p₁ q).le⟩)
    htrace hweak (truncationHeight_continuousOn data D F Z scale hs hu hF₁ hZ.continuousOn)
    (fun q hq => truncationHeight_eq_interior data D F Z scale hs hq.1) hfloor
  · intro q hq hn
    obtain hi | ⟨hx,hxR⟩ | ⟨hx,hxT⟩ := two_end_cut_faces c b R T Rpos Tpos hdis core q hq
    · exact (hn ⟨hi,hM q⟩).elim
    · simpa only [c.chart.left_inv hx] using (fc _ hxR).2.1.le
    · simpa only [b.chart.left_inv hx] using (fb _ hxT).2.1.le
  · intro ch x hx hq hg hnormal
    obtain ⟨hN,hcharge,hcurv⟩ := hmargin R (hr₀.trans hR) T (hr₀.trans hT) scale τ a a scale hs
      hτ ha ha hs.le F Z hF.continuousOn (fun q hq hn => (hz q hq hn).1) eqn ch x hx hq hg hnormal
    refine ⟨n*P₀ (ch.chart.symm x),?_,?_,hcurv.trans (mul_le_mul_of_nonneg_right hgrow (p₁ _).le)⟩
    · rw [coordinate_tensor_of_homotopy]; exact hN
    · rw [coordinate_tensor_of_homotopy]; exact hcharge.trans_le (mul_le_mul_of_nonneg_right hgrow (p₀ _).le)

/-- The fixed base penalty gives a strict gap on the same two-ended exhaustion. -/
theorem two_end_uniform_strict_height (c b : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hdis : Disjoint c.chart.source b.chart.source) (r₁ r₂ rate β : ℝ) (hrate : 0<rate)
    (hβ : 0<β) (hβ₁ : β<1) (S : Set M) (hS : IsCompact S) (hsupp : ∀ p∉S, data.secondFundamentalForm p=0)
    (hc : {y : SpatialPoint | r₁≤‖y‖} ⊆ c.chart.target)
    (hb : {y : SpatialPoint | r₂≤‖y‖} ⊆ b.chart.target)
    (hM : ∀ p : M, p∈(𝓡∂ 3).interior M)
    (hcore : (c.chart.source ∪ b.chart.source)ᶜ ⊆ interior (twoEndTruncation c b r₁ r₂))
    (initial : IsCompact (twoEndTruncation c b r₁ r₂))
    (dc : TensorDecay 2 rate (fun x => c.metricInCoordinates data x-1))
    (db : TensorDecay 2 rate (fun x => b.metricInCoordinates data x-1))
    (ρ P₀ P₁ : M → ℝ) (hρ : Continuous ρ) (h₀ : Continuous P₀) (h₁ : Continuous P₁)
    (p₀ : ∀ p, 0<P₀ p) (p₁ : ∀ p, 0<P₁ p)
    (w₀ : ∀ e∈({c,b} : Set (SmoothCoordinateChart M)), ∃ A≥(0:ℝ), ∃ L>(0:ℝ), ∃ r : ℝ,
      ∀ y : SpatialPoint, r<‖y‖ → ρ (e.chart.symm y)≤A*‖y‖^(-(4:ℝ)) ∧ L*‖y‖^(-(4:ℝ))≤P₀ (e.chart.symm y))
    (w₁ : ∀ e∈({c,b} : Set (SmoothCoordinateChart M)), ∃ L>(0:ℝ), ∃ r>(0:ℝ),
      ∀ y : SpatialPoint, r<‖y‖ → L*‖y‖^(-2*β)≤P₁ (e.chart.symm y)) :
    ∃ k>(0:ℝ), ∀ (scale ε : ℝ) (hs : 0<scale), 0<ε →
      ∀ penalty : ℝ → ℝ, Continuous penalty → penalty 0=1 →
      ∃ lower∈Ioo (-ε) 0, ∀ τ>(0:ℝ), ∃ R₀>(0:ℝ), ∀ R≥R₀, ∀ T≥R₀,
      let D := twoEndTruncation c b R T
      ∀ (s δ : ℝ), 0≤s → s<4 → δ≤1/8 →
      ∀ F Z : M → ℝ, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D → ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D →
      (∀ q∈D \ interior D, F q=0 ∧ Z q=0) →
      let d := ProfileHomotopy.dataAt data s
      EqOn (intrinsicFirstTrace d F Z 1 scale hs) (fun q => τ*F q) (interior D) →
      InteriorScalarBalance D d F Z scale s δ τ ε (2*(k*(1+scale))) hs ρ P₀ P₁ penalty →
      let H := truncationHeight data D F Z scale hs
      (∀ q∈D, -ε≤H q) → ∀ q∈D, lower≤H q := by
  obtain ⟨k,hk,he⟩ := two_end_uniform_strict_height_for_larger_penalties c b data hdis r₁ r₂ rate β hrate hβ hβ₁
    S hS hsupp hc hb hM hcore initial dc db ρ P₀ P₁ hρ h₀ h₁ p₀ p₁ w₀ w₁
  refine ⟨k,hk,?_⟩
  intro scale ε hs hε penalty hp hp0
  obtain ⟨lower,hl,he⟩ := he scale ε hs hε penalty hp hp0
  refine ⟨lower,hl,?_⟩
  intro τ hτ
  obtain ⟨r,hr,he⟩ := he τ hτ
  refine ⟨r,hr,?_⟩
  intro R hR T hT
  simpa only [mul_one] using he R hR T hT 1 le_rfl

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.two_end_uniform_strict_height
#print axioms JSPPenrose.FixedProfileJet.two_end_uniform_strict_height_for_larger_penalties
