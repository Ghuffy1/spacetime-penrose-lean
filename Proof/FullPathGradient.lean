import ActiveSupportCeiling

/-! The strict height and uniform derivative bounds on the entire closed
homotopy interval, for the regular fixed points of the prepared equations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Set Filter Manifold OuterAtlas ManifoldMixedGraph
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [ConnectedSpace M]

/-- With the closed height floor and the prepared geometry, every solution on a
fixed large cut has the same derivative bound, including the two outer faces.
The regular variational cut requires two derivatives of the first field and
one of the second field. The variational equations supply the scalar ceiling. -/
theorem two_end_full_path_gradient (c b : SmoothCoordinateChart M) (data : SmoothInitialData M)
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
      (∀ t, penalty t∈Icc (0:ℝ) 1) → (∀ t, 1≤t → penalty t=0) →
      ∃ lower∈Ioo (-ε) 0, ∀ τ>(0:ℝ), ∃ r>(0:ℝ), ∀ R≥r, ∀ T≥r,
      let D := twoEndTruncation c b R T
      ∀ δ∈Ioc (0:ℝ) (1/8), ∃ G≥(0:ℝ), ∀ s∈Icc (0:ℝ) 4, ∀ F Z : M → ℝ,
      let p := reflectedDirichletInput F Z n s δ τ ε (C*(1+n)^2) hn ρ P₀ P₁ penalty
      RegularVariationalCut (ProfileHomotopy.dataAt data s) p D →
      let H := truncationHeight data D F Z n hn
      (∀ q∈D, -ε≤H q) → ∀ q∈D, lower≤H q ∧ |Z q|≤G ∧ data.tangentNorm q (data.gradientWithin D Z q)≤G := by
  intro base P₀ P₁
  obtain ⟨core,hcore,support,κ,hκ,source,C,hC,fixedCut⟩ := two_end_closed_estimates_from_tensor_support c b data
    r₁ r₂ rate β geom hβ hβ₁ margin hm hmpos hmend
  obtain ⟨L,hL⟩ := (eventually_compact_subset_interior_twoEndTruncation c b geom.disjoint geom.core hcore).exists
  let ρ := fun q => κ*P₀ q
  obtain ⟨h₀,h₁,range,_,_⟩ := physical_two_end_penalty_weights c b geom.disjoint r₁ r₂ β hβ
    geom.first_exterior geom.second_exterior geom.core
  have w (q : M) : 0<ρ q ∧ P₀ q∈Icc (0:ℝ) 1 ∧ P₁ q∈Icc (0:ℝ) 1 :=
    ⟨(source q).1,⟨(range q).1.1.le,(range q).1.2⟩,⟨(range q).2.1.le,(range q).2.2⟩⟩
  refine ⟨κ,hκ,source,C,hC,?_⟩
  intro n ε hn hε penalty hp hp0 pr off
  obtain ⟨lower,hl,estimate⟩ := fixedCut n ε hn hε penalty hp hp0 pr off
  refine ⟨lower,hl,?_⟩
  intro τ hτ
  obtain ⟨r,hr,both⟩ := estimate τ hτ
  refine ⟨max r L,hr.trans_le (le_max_left _ _),?_⟩
  intro R hR T hT D δ hδ
  obtain ⟨B,onCore⟩ := two_end_active_support_ceiling c b data r₁ r₂ rate geom core hcore support n δ τ ε (C*(1+n)^2)
    hn hδ.1 hτ (by positivity) ρ P₀ P₁ (continuous_const.mul h₀.continuous) h₀.continuous h₁.continuous w penalty hp pr off L hL
  obtain ⟨G,hG,full⟩ := both R ((le_max_left _ _).trans hR) T ((le_max_left _ _).trans hT) δ hδ B
  refine ⟨G,hG,?_⟩
  intro s hs F Z p sol H floor
  apply full s hs F Z sol floor
  intro active q hq
  exact onCore R ((le_max_right _ _).trans hR) T ((le_max_right _ _).trans hT) s ⟨hs.1,active.le⟩
    F Z sol floor q hq.2

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.two_end_full_path_gradient
