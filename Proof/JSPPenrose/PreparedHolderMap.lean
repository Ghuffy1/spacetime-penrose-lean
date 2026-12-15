import JSPPenrose.PreparedHolderProblem

/-! The two solves define a single-valued map on Dirichlet prescriptions.
The construction works at zero viscosity and requires no floor condition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace JSPPenrose.FixedProfileJet
open Bundle Set Filter Metric Manifold MeasureTheory OuterAtlas ManifoldMixedGraph
open IntrinsicFixedProfileSecondMap ChartComparison IntrinsicH1
open scoped Topology ContDiff Manifold RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
local instance holderMapMeas : MeasurableSpace M := borel M
local instance holderMapBorel : BorelSpace M := ⟨rfl⟩

namespace PreparedHolderProblem
variable {data : SmoothInitialData M} (A : PreparedHolderProblem data) [ConnectedSpace M]

theorem existsUnique_response (s : ℝ) (Z : M → ℝ)
    (regZ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z A.cut)
    (holdZ : CutChartGradientHolder A.cut Z) :
    ∃! pair : (M → ℝ) × A.Space, A.Response s Z pair.1 pair.2 := by
  let d := ProfileHomotopy.dataAt data s
  let : SecondCountableTopology M := second_countable_of_two_end_cut A.c A.b A.R A.T A.compact
  obtain ⟨hc,_,_,solve⟩ := reflected_holder_first_and_frozen_second data A.c A.b
    A.r₁ A.r₂ A.rate A.geom A.R A.T A.hR A.hT A.largeR A.largeT s A.β A.hβ
  obtain ⟨F,cont,off,reg,eq,only,trace,second⟩ := solve Z regZ holdZ A.n A.τ A.hn A.hτ
  obtain ⟨e,unique,_⟩ := second A.δ A.ε A.κ A.size A.penalty A.pen
  obtain ⟨u,hu⟩ := unique.exists
  obtain ⟨h₀,h₁,_,_,_⟩ := physical_two_end_penalty_weights A.c A.b A.geom.disjoint
    A.r₁ A.r₂ A.β A.hβ A.geom.first_exterior A.geom.second_exterior A.geom.core
  obtain ⟨Y,rep,_⟩ := frozen_holder_realization data d A.c A.b A.r₁ A.r₂ A.rate A.geom
    A.R A.T A.hR A.hT A.largeR A.largeT (A.input s F Z) regZ reg off
    ((continuous_const.mul h₀.continuous).continuousOn) h₀.continuous.continuousOn
    h₁.continuous.continuousOn A.pen hc e u hu
  have sol : RealizesFrozen d (A.input s F Z) A.cut Y.val := ⟨hc,e,u,hu,rep⟩
  refine ⟨(F,Y),⟨cont,off,reg,eq,trace,sol⟩,?_⟩
  rintro ⟨G,X⟩ h
  have same : G = F := only G h.continuous h.off h.classicalFirst
  subst G
  exact Prod.ext rfl (RealizesFrozen.unique (Z := X) (Y := Y) h.second sol hc e unique)

def solve (s : ℝ) (Z : A.Space) : (M → ℝ) × A.Space :=
  (A.existsUnique_response s Z.val Z.property.regular Z.property.holder).exists.choose

def first (s : ℝ) (Z : A.Space) : M → ℝ := (A.solve s Z).1

def update (s : ℝ) (Z : A.Space) : A.Space := (A.solve s Z).2

theorem solve_spec (s : ℝ) (Z : A.Space) : A.Response s Z.val (A.first s Z) (A.update s Z) :=
  (A.existsUnique_response s Z.val Z.property.regular Z.property.holder).exists.choose_spec

theorem response_iff (s : ℝ) (Z : A.Space) (F : M → ℝ) (Y : A.Space) :
    A.Response s Z.val F Y ↔ F = A.first s Z ∧ Y = A.update s Z := by
  constructor
  · intro h
    have same : (F,Y) = A.solve s Z :=
      (A.existsUnique_response s Z.val Z.property.regular Z.property.holder).unique h (A.solve_spec s Z)
    exact ⟨congrArg Prod.fst same,congrArg Prod.snd same⟩
  · rintro ⟨rfl,rfl⟩
    exact A.solve_spec s Z

theorem regular_variational_cut_of_fixed (s : ℝ) (Z : A.Space) (fixed : A.update s Z = Z) :
    RegularVariationalCut (ProfileHomotopy.dataAt data s) (A.input s (A.first s Z) Z.val) A.cut := by
  have sol := A.solve_spec s Z
  rw [fixed] at sol
  exact ⟨sol.regular,Z.property.regular,
    fun q hq => ⟨sol.off q hq.2,Z.property.off q hq.2⟩,sol.trace,sol.second⟩

end PreparedHolderProblem
end JSPPenrose.FixedProfileJet
