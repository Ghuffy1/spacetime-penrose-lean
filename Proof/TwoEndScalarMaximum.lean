import PhysicalScalarMaximum
import TwoEndPhysicalEstimate

/-! The scalar ceiling and global derivative estimate on the actual two-ended cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Set Manifold OuterAtlas ManifoldMixedGraph
open scoped Manifold ContDiff Topology
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [ConnectedSpace M]

/-- The support used for the active part of the path is fixed by the prepared
data. On 1 ≤ s ≤ 4 the closed height floor alone suffices for the uniform
value and gradient estimates. The same constants cover 0 ≤ s < 1 once the
scalar is bounded on that fixed compact support. -/
theorem two_end_closed_estimates_from_tensor_support (c b : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (r₁ r₂ rate β : ℝ) (geom : PreparedHeightGeometry data c b r₁ r₂ rate) (hβ : 0<β) (hβ₁ : β<1)
    (margin : M → ℝ) (hm : Continuous margin) (hmpos : ∀ q, 0<margin q)
    (hmend : ∀ e∈({c,b}:Set (SmoothCoordinateChart M)), ∃ L>(0:ℝ), ∃ r : ℝ, ∀ y : SpatialPoint,
      r<‖y‖ → L*‖y‖^(-(4:ℝ))≤margin (e.chart.symm y)) :
    let base := max 1 (max r₁ r₂)
    let P₀ := twoEndWeight c b base 4
    let P₁ := twoEndWeight c b base (2*β)
    ∃ core : Set M, IsCompact core ∧ (∀ q∉core, data.secondFundamentalForm q=0) ∧
    ∃ κ∈Ioc (0:ℝ) 1, let ρ := fun q => κ*P₀ q
      (∀ q, 0<ρ q ∧ ρ q≤margin q/4) ∧ ∃ C>(0:ℝ),
      ∀ (n ε : ℝ) (hn : 0<n), 0<ε → ∀ penalty : ℝ → ℝ, Continuous penalty → penalty 0=1 →
      (∀ t, penalty t∈Icc (0:ℝ) 1) → (∀ t, 1≤t → penalty t=0) →
      ∃ lower∈Ioo (-ε) 0, ∀ τ>(0:ℝ), ∃ r>(0:ℝ), ∀ R≥r, ∀ T≥r,
      let D := twoEndTruncation c b R T
      ∀ δ∈Ioc (0:ℝ) (1/8), ∀ B : ℝ, ∃ G≥(0:ℝ), ∀ s∈Icc (0:ℝ) 4, ∀ F Z : M → ℝ,
      let p := reflectedDirichletInput F Z n s δ τ ε (C*(1+n)^2) hn ρ P₀ P₁ penalty
      RegularVariationalCut (ProfileHomotopy.dataAt data s) p D →
      let H := truncationHeight data D F Z n hn
      (∀ q∈D, -ε≤H q) → (s<1 → ∀ q∈D∩core, Z q≤B) →
      ∀ q∈D, lower≤H q ∧ |Z q|≤G ∧ data.tangentNorm q (data.gradientWithin D Z q)≤G := by
  intro base P₀ P₁
  obtain ⟨core,hcore,outside⟩ := geom.tensor_support
  obtain ⟨κ,hκ,marginBound,C,hC,height⟩ := two_end_closed_estimates c b data r₁ r₂ rate β geom hβ hβ₁
    margin hm hmpos hmend
  let ρ := fun q => κ*P₀ q
  obtain ⟨h₀,h₁,range,_,_⟩ := physical_two_end_penalty_weights c b geom.disjoint r₁ r₂ β hβ
    geom.first_exterior geom.second_exterior geom.core
  have hρ : Continuous ρ := continuous_const.mul h₀.continuous
  refine ⟨core,hcore,outside,κ,hκ,marginBound,C,hC,?_⟩
  intro n ε hn hε penalty hp hp0 hpr off
  obtain ⟨lower,hl,est⟩ := height n ε hn hε penalty hp hp0
  refine ⟨lower,hl,?_⟩
  intro τ hτ
  obtain ⟨r,hr,both⟩ := est τ hτ
  refine ⟨r,hr,?_⟩
  intro R hR T hT D δ hδ B
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geom.initial geom.first_exterior geom.second_exterior
  obtain ⟨ceiling,hceil,bound⟩ := variational_ceiling_from_tensor_support (M:=M) n δ τ ε (C*(1+n)^2) B
    hn hδ.1 hτ (by positivity) penalty hp hpr off
  obtain ⟨G,hG,deriv⟩ := both R hR T hT ceiling δ hδ.2
  refine ⟨G,hG,?_⟩
  intro s hs F Z p sol H floor compactBound
  apply deriv s hs F Z sol floor
  rcases hs.2.lt_or_eq with before | atFour
  · apply bound (ProfileHomotopy.dataAt data s) D core compact (fun y _ => geom.interior y) hcore.isClosed
      (fun y hy => by
        rw [ProfileHomotopy.dataAt_tensor,outside y hy]
        ext v w
        exact mul_zero _)
      ρ P₀ P₁ hρ h₀.continuous h₁.continuous _ s before F Z sol compactBound
    exact fun q _ => ⟨(marginBound q).1,⟨(range q).1.1.le,(range q).1.2⟩,
      ⟨(range q).2.1.le,(range q).2.2⟩⟩
  · subst s
    obtain ⟨_,e,u,eqn,rep⟩ := sol.energy_solution
    have tail : {x : SpatialPoint | r₁<‖x‖} ⊆ c.chart.target :=
      fun _ h => geom.first_exterior (show r₁<_ from h).le
    have zero := two_end_terminal_fields_and_height c b R T r₁ tail data p rfl hτ compact
      (fun y _ => geom.interior y) e u eqn rep sol.first_regular sol.second_regular.continuousOn sol.zero sol.first_equation
    intro y hy
    exact (zero.2.1 hy).le.trans hceil.le

/-- On the closed interval 1 ≤ s ≤ 4 the original equations on the two-ended
cut give a common derivative constant from the closed height floor. -/
theorem two_end_drift_free_gradient (data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (dis : Disjoint c.chart.source b.chart.source) (R T r : ℝ) (hR : 0<R) (hT : 0<T)
    (tail : {x : SpatialPoint | r<‖x‖}⊆c.chart.target) (hint : ∀ q : M, q∈(𝓡∂ 3).interior M)
    (n floor δ τ ε size : ℝ) (hn : 0<n) (hδ : 0<δ) (hτ : 0<τ) (hsize : 0≤size)
    (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ) (hρ : Continuous ρ) (h₀ : Continuous P₀) (h₁ : Continuous P₁)
    (hp : Continuous penalty) (hrange : ∀ t, penalty t∈Icc (0:ℝ) 1) (off : ∀ t, 1≤t → penalty t=0) :
    let D := twoEndTruncation c b R T
    IsCompact D → (c.chart.source ∪ b.chart.source)ᶜ⊆interior D →
    (∀ q∈D, 0<ρ q ∧ P₀ q∈Icc (0:ℝ) 1 ∧ P₁ q∈Icc (0:ℝ) 1) →
    ∃ G≥(0:ℝ), ∀ s∈Icc (1:ℝ) 4, ∀ F Z : M → ℝ,
      let p := reflectedDirichletInput F Z n s δ τ ε size hn ρ P₀ P₁ penalty
      RegularVariationalCut (ProfileHomotopy.dataAt data s) p D →
      (∀ q∈D, floor≤truncationHeight data D F Z n hn q) →
      ∀ q∈D, |Z q|≤G ∧ data.tangentNorm q (data.gradientWithin D Z q)≤G := by
  intro D compact core weights
  obtain ⟨ceiling,hceil,bound⟩ := variational_ceiling_from_tensor_support (M:=M) n δ τ ε size 0 hn hδ hτ hsize
    penalty hp hrange off
  obtain ⟨G,hG,deriv⟩ := two_end_variational_value_and_gradient data c b dis R T hR hT hint n floor ceiling
    δ τ ε size hn hτ ρ P₀ P₁ penalty hρ h₀ h₁ hp compact core
  refine ⟨G,hG,?_⟩
  intro s hs F Z p sol lower
  apply deriv s ⟨zero_le_one.trans hs.1,hs.2⟩ F Z sol lower
  rcases hs.2.lt_or_eq with before | atFour
  · exact bound _ D univ compact (fun y _ => hint y) isClosed_univ
      (fun y hy => (hy (mem_univ y)).elim) ρ P₀ P₁ hρ h₀ h₁ weights s before F Z sol
      (fun h => ((not_lt_of_ge hs.1) h).elim)
  · subst s
    obtain ⟨_,e,u,eqn,rep⟩ := sol.energy_solution
    have zero := two_end_terminal_fields_and_height c b R T r tail data p rfl hτ compact
      (fun y _ => hint y) e u eqn rep sol.first_regular sol.second_regular.continuousOn sol.zero sol.first_equation
    exact fun y hy => (zero.2.1 hy).le.trans hceil.le

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.two_end_closed_estimates_from_tensor_support
#print axioms JSPPenrose.FixedProfileJet.two_end_drift_free_gradient
