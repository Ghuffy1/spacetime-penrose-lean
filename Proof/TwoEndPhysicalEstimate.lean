import TwoEndClosedHeight
import TwoEndClassicalEstimate

/-! The uniform estimates for solutions of the original global energy equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Set Manifold OuterAtlas ManifoldMixedGraph FixedAxisFreezing
open scoped Manifold ContDiff Topology
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- With a common lower height and upper scalar value, the first trace and the global
variational equation control the entire closed cut, including its one-sided derivatives. -/
theorem two_end_variational_value_and_gradient (data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (hdis : Disjoint c.chart.source b.chart.source) (R T : ℝ) (hR : 0<R) (hT : 0<T)
    (hM : ∀ q : M, q∈(𝓡∂ 3).interior M) (scale floor ceiling δ τ ε size : ℝ) (hs : 0<scale) (hτ : 0<τ)
    (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ)
    (hρ : Continuous ρ) (h₀ : Continuous P₀) (h₁ : Continuous P₁) (hp : Continuous penalty) :
    let D := twoEndTruncation c b R T
    IsCompact D → (c.chart.source ∪ b.chart.source)ᶜ ⊆ interior D →
    ∃ G≥(0:ℝ), ∀ s∈Icc (0:ℝ) 4, ∀ F Z : M → ℝ,
      let p := reflectedDirichletInput F Z scale s δ τ ε size hs ρ P₀ P₁ penalty
      RegularVariationalCut (ProfileHomotopy.dataAt data s) p D →
      (∀ q∈D, floor≤truncationHeight data D F Z scale hs q) → (∀ q∈D, Z q≤ceiling) →
      ∀ q∈D, |Z q|≤G ∧ data.tangentNorm q (data.gradientWithin D Z q)≤G := by
  intro D hD hcore
  obtain ⟨G,hG,he⟩ := two_end_C1_solution_estimate data c b hdis R T hR hT (fun q _ => hM q)
    (fun q _ => hM q) scale floor ceiling δ τ ε size hs hτ ρ P₀ P₁ penalty hρ h₀ h₁ hp hD hcore (fun q _ => hM q)
  refine ⟨G,hG,?_⟩
  intro s hs₀ F Z p sol hfloor hceil
  exact he s F Z 1 s sol.first_regular sol.second_regular sol.zero (by norm_num) hs₀
    (solves_first_trace_of_intrinsic_equation D (ProfileHomotopy.dataAt data s) F Z 1 scale τ hs
      sol.first_regular sol.first_equation) sol.interior_equation hfloor hceil

/-- Both a strict height gap and a derivative estimate for the same global weak
solutions and the manuscript's penalty C(1+n)². Only the derivative constant
may depend on the two large outer radii, the fixed scalar ceiling and δ. -/
theorem two_end_closed_estimates [ConnectedSpace M] (c b : SmoothCoordinateChart M) (data : SmoothInitialData M)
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
      ∀ (ceiling δ : ℝ), δ≤1/8 → ∃ G≥(0:ℝ), ∀ s∈Icc (0:ℝ) 4, ∀ F Z : M → ℝ,
      let p := reflectedDirichletInput F Z n s δ τ ε (C*(1+n)^2) hn ρ P₀ P₁ penalty
      RegularVariationalCut (ProfileHomotopy.dataAt data s) p D →
      let H := truncationHeight data D F Z n hn
      (∀ q∈D, -ε≤H q) → (∀ q∈D, Z q≤ceiling) →
      ∀ q∈D, lower≤H q ∧ |Z q|≤G ∧ data.tangentNorm q (data.gradientWithin D Z q)≤G := by
  intro base P₀ P₁
  obtain ⟨κ,hκ,hmargin,C,hC,hheight⟩ := two_end_closed_variational_height c b data r₁ r₂ rate β geom hβ hβ₁
    margin hm hmpos hmend
  let ρ := fun q => κ*P₀ q
  obtain ⟨h₀,h₁,_,_,_⟩ := physical_two_end_penalty_weights c b geom.disjoint r₁ r₂ β hβ
    geom.first_exterior geom.second_exterior geom.core
  have hρ : Continuous ρ := continuous_const.mul h₀.continuous
  refine ⟨κ,hκ,hmargin,C,hC,?_⟩
  intro n ε hn hε penalty hp hp0
  obtain ⟨lower,hl,hgap⟩ := hheight n ε hn hε penalty hp hp0
  refine ⟨lower,hl,?_⟩
  intro τ hτ
  obtain ⟨r,hr,he⟩ := hgap τ hτ
  let cutoff := max r (max r₁ r₂)
  refine ⟨cutoff,hr.trans_le (le_max_left _ _),?_⟩
  intro R hR T hT D ceiling δ hδ
  have hrR : r≤R := (le_max_left _ _).trans hR
  have hrT : r≤T := (le_max_left _ _).trans hT
  have hD : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geom.initial geom.first_exterior geom.second_exterior
  have hcore : (c.chart.source ∪ b.chart.source)ᶜ ⊆ interior D := geom.core.trans
    (interior_mono (twoEndTruncation_mono c b
      ((le_max_left _ _).trans ((le_max_right _ _).trans hR))
      ((le_max_right _ _).trans ((le_max_right _ _).trans hT))))
  obtain ⟨G,hG,hd⟩ := two_end_variational_value_and_gradient data c b geom.disjoint R T (hr.trans_le hrR)
    (hr.trans_le hrT) geom.interior n (-ε) ceiling δ τ ε (C*(1+n)^2) hn hτ ρ P₀ P₁ penalty
    hρ h₀.continuous h₁.continuous hp hD hcore
  refine ⟨G,hG,?_⟩
  intro s hs F Z p sol H hfloor hceil q hq
  exact ⟨he R hrR T hrT s hs δ hδ F Z sol hfloor q hq,hd s hs F Z sol hfloor hceil q hq⟩

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.two_end_variational_value_and_gradient
#print axioms JSPPenrose.FixedProfileJet.two_end_closed_estimates
