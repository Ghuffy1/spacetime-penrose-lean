import TwoEndVariationalBalance
import TwoEndUniformHeight
import JSPPenrose.TwoEndPreparedSource

/-! Strict height for the physical quadratic-size penalty on the entire homotopy. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Set Manifold MeasureTheory OuterAtlas ManifoldMixedGraph
open scoped ContDiff Topology Manifold Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

/-- Fixed geometric hypotheses for the reflected asymptotically Euclidean manifold. -/
structure PreparedHeightGeometry (data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) : Prop where
  disjoint : Disjoint c.chart.source b.chart.source
  positive_rate : 0<rate
  first_exterior : {y : SpatialPoint | r₁≤‖y‖} ⊆ c.chart.target
  second_exterior : {y : SpatialPoint | r₂≤‖y‖} ⊆ b.chart.target
  interior : ∀ q : M, q∈(𝓡∂ 3).interior M
  core : (c.chart.source ∪ b.chart.source)ᶜ ⊆ _root_.interior (twoEndTruncation c b r₁ r₂)
  initial : IsCompact (twoEndTruncation c b r₁ r₂)
  first_decay : TensorDecay 2 rate (fun x => c.metricInCoordinates data x-1)
  second_decay : TensorDecay 2 rate (fun x => b.metricInCoordinates data x-1)
  tensor_support : ∃ S : Set M, IsCompact S ∧ ∀ q∉S, data.secondFundamentalForm q=0

/-- Chapter 4's weights and penalty size work for every regular global
variational solution on the closed interval [0,4]. The strict gap precedes the
capillarity, the two outer radii, the homotopy parameter and both fields. -/
theorem two_end_closed_variational_height [ConnectedSpace M]
    (c b : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (r₁ r₂ rate β : ℝ) (geom : PreparedHeightGeometry data c b r₁ r₂ rate) (hβ : 0<β) (hβ₁ : β<1)
    (margin : M → ℝ) (hm : Continuous margin) (hmpos : ∀ q, 0<margin q)
    (hmend : ∀ e∈({c,b}:Set (SmoothCoordinateChart M)), ∃ L>(0:ℝ), ∃ r : ℝ, ∀ y : SpatialPoint,
      r<‖y‖ → L*‖y‖^(-(4:ℝ))≤margin (e.chart.symm y)) :
    let base := max 1 (max r₁ r₂)
    let P₀ := twoEndWeight c b base 4
    let P₁ := twoEndWeight c b base (2*β)
    ∃ κ∈Ioc (0:ℝ) 1, let ρ := fun q => κ*P₀ q
      (∀ q, 0<ρ q ∧ ρ q≤margin q/4) ∧ ∃ C>(0:ℝ),
      ∀ (n ε : ℝ) (hn : 0<n), 0<ε → ∀ penalty : ℝ → ℝ, Continuous penalty → penalty 0=1 →
      ∃ lower∈Ioo (-ε) 0, ∀ τ>(0:ℝ), ∃ r>(0:ℝ), ∀ R≥r, ∀ T≥r,
      let D := twoEndTruncation c b R T
      ∀ s∈Icc (0:ℝ) 4, ∀ δ≤(1/8:ℝ), ∀ F Z : M → ℝ,
      let p := reflectedDirichletInput F Z n s δ τ ε (C*(1+n)^2) hn ρ P₀ P₁ penalty
      RegularVariationalCut (ProfileHomotopy.dataAt data s) p D →
      let H := truncationHeight data D F Z n hn
      (∀ q∈D, -ε≤H q) → ∀ q∈D, lower≤H q := by
  intro base P₀ P₁
  obtain ⟨κ,hκ,hκ₁,hρ,hmargin,_,_⟩ := two_end_source_below_prepared_margin c b geom.disjoint r₁ r₂
    geom.first_exterior geom.second_exterior geom.core geom.initial margin hm hmpos hmend
  let ρ := fun q => κ*P₀ q
  obtain ⟨h₀,h₁,hpos,_,_⟩ := physical_two_end_penalty_weights c b geom.disjoint r₁ r₂ β hβ
    geom.first_exterior geom.second_exterior geom.core
  obtain ⟨w₀,w₁⟩ := physical_two_end_penalty_tail_inputs c b geom.disjoint r₁ r₂ β κ hβ hκ.le
    geom.first_exterior geom.second_exterior geom.core
  obtain ⟨S,hS,hK⟩ := geom.tensor_support
  obtain ⟨k,hk,hpre⟩ := two_end_uniform_strict_height_for_larger_penalties c b data geom.disjoint
    r₁ r₂ rate β geom.positive_rate hβ hβ₁ S hS hK geom.first_exterior geom.second_exterior geom.interior
    geom.core geom.initial geom.first_decay geom.second_decay ρ P₀ P₁ hρ.continuous h₀.continuous h₁.continuous
    (fun q => (hpos q).1.1) (fun q => (hpos q).2.1) w₀ w₁
  refine ⟨κ,⟨hκ,hκ₁⟩,hmargin,2*k,by positivity,?_⟩
  intro n ε hn hε penalty hp hp0
  obtain ⟨lower,hl,hgap⟩ := hpre n ε hn hε penalty hp hp0
  refine ⟨lower,hl,?_⟩
  intro τ hτ
  obtain ⟨r,hr,hradii⟩ := hgap τ hτ
  refine ⟨r,hr,?_⟩
  intro R hR T hT D s hs δ hδ F Z p sol H hfloor
  rcases hs.2.lt_or_eq with hlt | hfour
  · have eqn := sol.interior_equation
    change InteriorScalarBalance D (ProfileHomotopy.dataAt data s) F Z n s δ τ ε
      ((2*k)*(1+n)^2) hn ρ P₀ P₁ penalty at eqn
    rw [show (2*k)*(1+n)^2=2*(k*(1+n)*(1+n)) by ring] at eqn
    exact hradii R hR T hT (1+n) (by linarith) s δ hs.1 hlt hδ F Z
      sol.first_regular sol.second_regular sol.zero sol.first_equation eqn hfloor
  · subst s
    have hD : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geom.initial geom.first_exterior geom.second_exterior
    obtain ⟨_,e,u,hw,hrep⟩ := sol.energy_solution
    have tail : {x : SpatialPoint | r₁<‖x‖} ⊆ c.chart.target := by
      intro x hx
      exact geom.first_exterior (show r₁≤‖x‖ from (show r₁<‖x‖ from hx).le)
    have hz := two_end_terminal_fields_and_height c b R T r₁ tail
      data p rfl hτ hD (fun q _ => geom.interior q) e u hw hrep sol.first_regular sol.second_regular.continuousOn
      sol.zero sol.first_equation
    intro q hq
    exact hl.2.le.trans_eq (hz.2.2 hq).symm

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.two_end_closed_variational_height
