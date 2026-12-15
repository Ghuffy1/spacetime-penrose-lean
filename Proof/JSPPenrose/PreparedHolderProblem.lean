import JSPPenrose.FrozenHolderRealization
import JSPPenrose.ReflectedHolderFrozenStep

/-! The Dirichlet problem on a fixed double. The continuation parameter
does not enter its domain. Energy estimates serve as witnesses, and do not
affect the value of a solution of the weak equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace JSPPenrose.FixedProfileJet
open Bundle Set Filter Metric Manifold MeasureTheory OuterAtlas ManifoldMixedGraph
open IntrinsicFixedProfileSecondMap ChartComparison IntrinsicH1
open scoped Topology ContDiff Manifold RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
local instance holderProblemMeas : MeasurableSpace M := borel M
local instance holderProblemBorel : BorelSpace M := ⟨rfl⟩

def RealizesFrozen (d : SmoothInitialData M) (p : OriginalProfileInput M) (D : Set M)
    (Z : M → ℝ) : Prop :=
  ∃ (hc : IsCompact (closure (interior D))) (e : OriginalProfileEstimates d p (interior D))
    (u : IntrinsicH1 d (interior D) hc), original_variational_balance_on_cut d p (interior D) hc e u ∧
    (valueMap d hc u : M → ℝ) =ᵐ[d.volume.restrict (interior D)] Z

theorem RealizesFrozen.witness {d : SmoothInitialData M} {p : OriginalProfileInput M}
    {D : Set M} {Z : M → ℝ} (sol : RealizesFrozen d p D Z)
    (hc : IsCompact (closure (interior D))) (e : OriginalProfileEstimates d p (interior D)) :
    ∃ u : IntrinsicH1 d (interior D) hc, original_variational_balance_on_cut d p (interior D) hc e u ∧
      (valueMap d hc u : M → ℝ) =ᵐ[d.volume.restrict (interior D)] Z := by
  obtain ⟨_,e',u,hu,rep⟩ := sol
  have same := ContinuousIntrinsicWeightedCoefficient.form_eq_of_weighted_tensor_eq
    hc e.coefficient e'.coefficient (by
      intro q _ a b
      rw [e.weight_eq,e.tensor_eq,e'.weight_eq,e'.tensor_eq])
  refine ⟨u,?_,rep⟩
  intro test
  rw [same]
  exact hu test

theorem RealizesFrozen.unique [SecondCountableTopology M] {d : SmoothInitialData M}
    {p : OriginalProfileInput M} {D : Set M} {Z Y : HolderPrescription D}
    (a : RealizesFrozen d p D Z.val) (b : RealizesFrozen d p D Y.val)
    (hc : IsCompact (closure (interior D))) (e : OriginalProfileEstimates d p (interior D))
    (only : ∃! u : IntrinsicH1 d (interior D) hc, original_variational_balance_on_cut d p (interior D) hc e u) :
    Z = Y := by
  obtain ⟨u,hu,rep⟩ := a.witness hc e
  obtain ⟨v,hv,rep'⟩ := b.witness hc e
  have eq := only.unique hu hv
  subst v
  exact Subtype.ext (HolderDirichletOn.ext_ae d Z.property Y.property
    (Filter.EventuallyEq.trans (Filter.EventuallyEq.symm rep) rep'))

structure PreparedHolderProblem (data : SmoothInitialData M) where
  c : SmoothCoordinateChart M
  b : SmoothCoordinateChart M
  r₁ : ℝ
  r₂ : ℝ
  rate : ℝ
  geom : PreparedHeightGeometry data c b r₁ r₂ rate
  R : ℝ
  T : ℝ
  hR : 0 < R
  hT : 0 < T
  largeR : r₁ ≤ R
  largeT : r₂ ≤ T
  n : ℝ
  hn : 4 ≤ n
  τ : ℝ
  hτ : 0 < τ
  β : ℝ
  hβ : 0 < β
  δ : ℝ
  ε : ℝ
  κ : ℝ
  size : ℝ
  penalty : ℝ → ℝ
  pen : Continuous penalty

namespace PreparedHolderProblem
variable {data : SmoothInitialData M} (A : PreparedHolderProblem data)

def cut : Set M := twoEndTruncation A.c A.b A.R A.T

theorem compact : IsCompact A.cut :=
  isCompact_twoEndTruncation_of_one_cut A.c A.b A.geom.initial
    A.geom.first_exterior A.geom.second_exterior

omit [T2Space M] in
theorem positive : 0 < A.n := by linarith only [A.hn]

def input (s : ℝ) (F Z : M → ℝ) : OriginalProfileInput M :=
  let base := max 1 (max A.r₁ A.r₂)
  let P₀ := twoEndWeight A.c A.b base 4
  let P₁ := twoEndWeight A.c A.b base (2*A.β)
  reflectedDirichletInput F Z A.n s A.δ A.τ A.ε A.size A.positive (fun q => A.κ*P₀ q) P₀ P₁ A.penalty

abbrev Space := HolderPrescription A.cut

structure Response (s : ℝ) (Z : M → ℝ) (F : M → ℝ) (Y : A.Space) : Prop where
  continuous : Continuous F
  off : ∀ q ∉ interior A.cut, F q = 0
  regular : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F A.cut
  classicalFirst : ClassicalCapillaryFirstOn (ProfileHomotopy.dataAt data s) A.cut Z F A.n 0 A.τ
  trace : EqOn (intrinsicFirstTrace (ProfileHomotopy.dataAt data s) F Z 1 A.n A.positive)
    (fun q => A.τ * F q) (interior A.cut)
  second : RealizesFrozen (ProfileHomotopy.dataAt data s) (A.input s F Z) A.cut Y.val

end PreparedHolderProblem
end JSPPenrose.FixedProfileJet
