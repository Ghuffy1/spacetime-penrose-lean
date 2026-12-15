import JSPPenrose.PreparedHolderTerminal
import FullPathPair

/-! The fixed points of the actual two-step map have a strict floor and
a uniform C¹ bound on each sufficiently large fixed cut, provided they
are in the closed height constraint. No bound on their derivatives is
part of the hypothesis on the height. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace JSPPenrose.FixedProfileJet
open Bundle Set Filter Metric Manifold MeasureTheory OuterAtlas ManifoldMixedGraph
open IntrinsicFixedProfileSecondMap ChartComparison IntrinsicH1
open scoped Topology ContDiff Manifold RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
local instance holderPathMeas : MeasurableSpace M := borel M
local instance holderPathBorel : BorelSpace M := ⟨rfl⟩

namespace PreparedHolderProblem
variable {data : SmoothInitialData M} (A : PreparedHolderProblem data) [ConnectedSpace M]

def height (s : ℝ) (Z : A.Space) :=
  truncationHeight data A.cut (A.first s Z) Z.val A.n A.positive

def ClosedFloor (s : ℝ) (Z : A.Space) : Prop := ∀ q ∈ A.cut, -A.ε ≤ A.height s Z q

def StrictFloor (s : ℝ) (Z : A.Space) : Prop := ∀ q ∈ A.cut, -A.ε < A.height s Z q

def PathEstimate (lower G : ℝ) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 4, ∀ Z : A.Space, A.update s Z = Z → A.ClosedFloor s Z →
    ∀ q ∈ A.cut, lower ≤ A.height s Z q ∧ |A.first s Z q| ≤ G ∧ |Z.val q| ≤ G ∧
      data.tangentNorm q (data.gradientWithin A.cut (A.first s Z) q) ≤ G ∧
      data.tangentNorm q (data.gradientWithin A.cut Z.val q) ≤ G

theorem strict_of_closed {lower G : ℝ} (hl : -A.ε < lower) (est : A.PathEstimate lower G)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 4) {Z : A.Space} (fix : A.update s Z = Z)
    (closed : A.ClosedFloor s Z) : A.StrictFloor s Z :=
  fun q hq => hl.trans_le (est s hs Z fix closed q hq).1

theorem terminal_admissible (he : 0 < A.ε) :
    A.StrictFloor 4 (zeroPrescription A.cut) := by
  have h := (A.terminal_fixed).2 _ (A.update_four (zeroPrescription A.cut))
  intro q hq
  unfold height
  rw [h.2.2 hq]
  exact neg_lt_zero.mpr he

end PreparedHolderProblem

theorem prepared_holder_path_estimates [ConnectedSpace M] (c b : SmoothCoordinateChart M) (data : SmoothInitialData M)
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
      ∃ G≥(0:ℝ), A.PathEstimate lower G := by
  intro base P₀
  obtain ⟨κ,hκ,source,C,hC,prepared⟩ := two_end_full_path_pair c b data r₁ r₂ rate β geom hβ hβ₁
    margin hm hmpos hmend
  refine ⟨κ,hκ,source,C,hC,?_⟩
  intro n ε hn hε penalty hp atZero pr off
  have pos : 0 < n := by linarith only [hn]
  obtain ⟨lower,hl,estimate⟩ := prepared n ε pos hε penalty hp atZero pr off
  refine ⟨lower,hl,?_⟩
  intro τ hτ
  obtain ⟨r,hr,cuts⟩ := estimate τ hτ
  refine ⟨max r (max r₁ r₂),hr.trans_le (le_max_left _ _),?_⟩
  intro R hR T hT
  have gR : r ≤ R := (le_max_left _ _).trans hR
  have gT : r ≤ T := (le_max_left _ _).trans hT
  refine ⟨hr.trans_le gR,hr.trans_le gT,
    (le_max_left _ _).trans ((le_max_right _ _).trans hR),
    (le_max_right _ _).trans ((le_max_right _ _).trans hT),?_⟩
  intro δ hδ A
  obtain ⟨G,hG,path⟩ := cuts R gR T gT δ hδ
  exact ⟨G,hG,fun s hs Z fix floor => path s hs (A.first s Z) Z.val
    (A.regular_variational_cut_of_fixed s Z fix) floor⟩

end JSPPenrose.FixedProfileJet
