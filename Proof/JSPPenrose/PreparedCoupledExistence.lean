import JSPPenrose.FixedPreparedCut

/-! Two-field existence for each sufficiently large pair of cut radii. The lower
height barrier is uniform in the radii, positive capillarity and truncation parameter. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace JSPPenrose.FixedProfileJet
open Bundle Set Filter Metric Manifold MeasureTheory OuterAtlas ManifoldMixedGraph
open IntrinsicFixedProfileSecondMap ChartComparison IntrinsicH1
open scoped Topology ContDiff Manifold RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
local instance coupledExistenceMeas : MeasurableSpace M := borel M
local instance coupledExistenceBorel : BorelSpace M := ⟨rfl⟩

open PreparedHolderProblem

theorem prepared_coupled_existence [ConnectedSpace M] (c b : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (r₁ r₂ rate β : ℝ) (geom : PreparedHeightGeometry data c b r₁ r₂ rate) (hβ : 0<β) (hβ₁ : β<1)
    (margin : M → ℝ) (hm : Continuous margin) (hmpos : ∀ q, 0<margin q)
    (hmend : ∀ e∈({c,b}:Set (SmoothCoordinateChart M)), ∃ L>(0:ℝ), ∃ r : ℝ, ∀ y : SpatialPoint,
      r<‖y‖ → L*‖y‖^(-(4:ℝ))≤margin (e.chart.symm y)) :
    let base := max 1 (max r₁ r₂)
    let P₀ := twoEndWeight c b base 4
    ∃ κ∈Ioc (0:ℝ) 1, let ρ := fun q => κ*P₀ q
      (∀ q, 0<ρ q ∧ ρ q≤margin q/4) ∧ ∃ C>(0:ℝ),
      ∀ (n ε : ℝ) (hn : 4 ≤ n), 0<ε → ∀ penalty : ℝ → ℝ, ∀ pen : Continuous penalty, penalty 0=1 →
      (∀ t, penalty t∈Icc (0:ℝ) 1) → (∀ t, 1≤t → penalty t=0) →
      ∃ lower∈Ioo (-ε) 0, ∀ τ : ℝ, ∀ hτ : 0<τ, ∃ r>(0:ℝ), ∀ R≥r, ∀ T≥r,
      ∃ (hR : 0<R) (hT : 0<T) (largeR : r₁≤R) (largeT : r₂≤T),
      ∀ δ∈Ioc (0:ℝ) (1/8),
      let A : PreparedHolderProblem data :=
        ⟨c,b,r₁,r₂,rate,geom,R,T,hR,hT,largeR,largeT,n,hn,τ,hτ,β,hβ,δ,ε,κ,C*(1+n)^2,penalty,pen⟩
      ∃ G≥(0:ℝ), A.PathEstimate lower G ∧
        ∃ Z : A.Input, A.nextField 0 Z = Z ∧ A.StrictFloor 0 (A.decode Z) ∧
          (∀ q ∈ A.cut, lower ≤ A.height 0 (A.decode Z) q) ∧
          RegularVariationalCut (ProfileHomotopy.dataAt data 0)
            (A.input 0 (A.scalar 0 Z).val Z.val.val) A.cut ∧
          ‖A.scalar 0 Z‖ ≤ G ∧ ‖Z‖ ≤ G := by
  intro base P₀
  obtain ⟨κ,hκ,source,C,hC,path⟩ := prepared_holder_path_estimates c b data r₁ r₂ rate β
    geom hβ hβ₁ margin hm hmpos hmend
  refine ⟨κ,hκ,source,C,hC,?_⟩
  intro n ε hn hε penalty hp atZero pr off
  obtain ⟨lower,hl,allτ⟩ := path n ε hn hε penalty hp atZero pr off
  refine ⟨lower,hl,?_⟩
  intro τ hτ
  obtain ⟨r,hr,cuts⟩ := allτ τ hτ
  refine ⟨r,hr,?_⟩
  intro R hR T hT
  obtain ⟨prR,prT,lR,lT,allδ⟩ := cuts R hR T hT
  refine ⟨prR,prT,lR,lT,?_⟩
  intro δ hδ A
  obtain ⟨G,hG,est⟩ := allδ δ hδ
  obtain ⟨Z,fix,strict,sol,bound⟩ := A.fixed_at_zero_of_path_estimate hε hG hl.1 est
  refine ⟨G,hG,est,Z,fix,strict,?_,sol,bound⟩
  have floor := est 0 ⟨le_rfl,by norm_num⟩ _ ((A.nextField_eq_self 0 Z).mp fix)
    (fun q hq => (strict q hq).le)
  exact fun q hq => (floor q hq).1

end JSPPenrose.FixedProfileJet
