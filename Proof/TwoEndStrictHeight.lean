module

public import FixedTruncationHeight
public import TwoEndGradient
public import JSPPenrose.BothOuterHeights

/-! A strict height gap on both outer faces and the entire closed truncation. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet

open Set Manifold FixedAxisFreezing OuterAtlas
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

/-- A family of fixed cuts of the prepared two-ended manifold. For each
sufficiently large pair of radii the penalty and height gap are chosen before
the solutions and the homotopy parameter. Only the closed floor is assumed. -/
theorem two_end_cut_strict_height (c b : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hdis : Disjoint c.chart.source b.chart.source) (r₁ r₂ rate β : ℝ)
    (hrate : 0<rate) (hβ : 0<β) (hβ₁ : β<1)
    (S : Set M) (hS : IsCompact S) (hsupp : ∀ p ∉ S, data.secondFundamentalForm p = 0)
    (hc : {y : SpatialPoint | r₁≤‖y‖} ⊆ c.chart.target)
    (hb : {y : SpatialPoint | r₂≤‖y‖} ⊆ b.chart.target)
    (hM : ∀ p : M, p∈(𝓡∂ 3).interior M)
    (hcore : (c.chart.source ∪ b.chart.source)ᶜ ⊆ interior (twoEndTruncation c b r₁ r₂))
    (initial : IsCompact (twoEndTruncation c b r₁ r₂))
    (dc : TensorDecay 1 rate (fun x => c.metricInCoordinates data x-1))
    (db : TensorDecay 1 rate (fun x => b.metricInCoordinates data x-1))
    (ρ P₀ P₁ : M → ℝ) (hρ : Continuous ρ) (h₀ : Continuous P₀) (h₁ : Continuous P₁)
    (p₀ : ∀ p, 0<P₀ p) (p₁ : ∀ p, 0<P₁ p)
    (scale ε τ : ℝ) (hs : 0<scale) (hε : 0<ε) (hτ : 0<τ) :
    ∃ R₀>(0:ℝ), ∀ R≥R₀, ∀ T≥R₀, let D := twoEndTruncation c b R T
      ∃ k>(0:ℝ), ∀ penalty : ℝ → ℝ, Continuous penalty → penalty 0=1 →
      ∃ lower∈Ioo (-ε) 0, ∀ (s δ : ℝ), 0≤s → s<4 → δ≤1/8 →
      ∀ F Z : M → ℝ, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D → ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D →
      (∀ q∈D \ interior D, F q=0 ∧ Z q=0) →
      let d := ProfileHomotopy.dataAt data s
      EqOn (intrinsicFirstTrace d F Z 1 scale hs) (fun q => τ*F q) (interior D) →
      InteriorScalarBalance D d F Z scale s δ τ ε (2*(k*(1+scale))) hs ρ P₀ P₁ penalty →
      let H := truncationHeight data D F Z scale hs
      (∀ q∈D, -ε ≤ H q) → ∀ q∈D, lower ≤ H q := by
  obtain ⟨_,_,hfaces⟩ := physical_dataAt_two_outer_heights c b data hdis r₁ r₂ rate β hrate hβ hβ₁
    S hS hsupp hc hb (fun p _ => hM p) (fun p _ => hM p) hcore initial dc db
  obtain ⟨r,hr,hface⟩ := hfaces scale ε τ hs hε hτ
  let R₀ := max r (max r₁ r₂)
  refine ⟨R₀,hr.trans_le (le_max_left _ _),?_⟩
  intro R hR T hT D
  have hrR : r≤R := (le_max_left _ _).trans hR
  have hrT : r≤T := (le_max_left _ _).trans hT
  have hcore' : (c.chart.source ∪ b.chart.source)ᶜ ⊆ interior D := hcore.trans
    (interior_mono (twoEndTruncation_mono c b
      ((le_max_left _ _).trans ((le_max_right _ _).trans hR))
      ((le_max_right _ _).trans ((le_max_right _ _).trans hT))))
  have hu := uniqueMDiffOn_twoEndTruncation c b hdis R T (hr.trans_le hrR) (hr.trans_le hrT) hcore'
  have hD : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b initial hc hb
  obtain ⟨k,hk,hpen⟩ := fixed_truncation_strict_height D data hD hu (fun q _ => hM q) S hS hsupp
    ρ P₀ P₁ hρ h₀ h₁ p₀ p₁
  refine ⟨k,hk,?_⟩
  intro penalty hp hp0
  obtain ⟨lower,hl,hband⟩ := hpen scale ε hs hε penalty hp hp0
  refine ⟨lower,hl,?_⟩
  intro s δ hs₀ hs₄ hδ F Z hF hZ hzero d htrace hweak H hfloor
  apply hband s δ τ hs₀ hs₄ hδ hτ F Z hF hZ (fun q hq => (hzero q hq).1) htrace hweak hfloor
  have hd (p : M) (hq : p∈D) (hn : p∉interior D ∩ (𝓡∂ 3).interior M) :=
    hzero p ⟨hq,fun h => hn ⟨h,hM p⟩⟩
  obtain ⟨fc,fb⟩ := hface R hrR T hrT s F Z 1 (by norm_num) (hF.of_le (by norm_num)) hd
    (solves_first_trace_of_intrinsic_equation D d F Z 1 scale τ hs hF htrace)
  intro p hup
  obtain hi | ⟨hsr,hrp⟩ | ⟨hsr,htp⟩ := two_end_cut_faces c b R T (hr.trans_le hrR) (hr.trans_le hrT)
    hdis hcore' p hup.1
  · exact (hup.2 hi).elim
  · simpa only [c.chart.left_inv hsr] using (fc _ hrp).2.1.le
  · simpa only [b.chart.left_inv hsr] using (fb _ htp).2.1.le

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.two_end_cut_strict_height
