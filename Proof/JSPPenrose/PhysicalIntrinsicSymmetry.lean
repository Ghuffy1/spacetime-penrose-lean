import JSPPenrose.PhysicalIntrinsicMetric
import JSPPenrose.ExhaustionSymmetricFlux
import JSPPenrose.AdaptedSurfaceNormal

/-! The same sheet exchange is an isometry of the physical metric. Both signs from the odd differential cancel. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


variable {P} {J : SheetReflection data}

theorem LocalLimit.height_even (G : P.LocalLimit) (hs : G.symmetric J) (x : M) :
    P.height G.F G.Z (J.map x) = P.height G.F G.Z x := by
  unfold height
  rw [hs.2.2 x,J.gradient_odd G.F hs.2.1 x ((G.regular.1 _).mdifferentiableAt one_ne_zero),
    data.tangentNorm_neg,J.push_norm]

theorem LocalLimit.first_odd_differential (G : P.LocalLimit) (hs : G.symmetric J)
    (x : M) (v : SpatialTangent x) :
    mvfderiv (I:=𝓡∂ 3) G.F (J.map x) (J.push x v) = -mvfderiv (I:=𝓡∂ 3) G.F x v := by
  have h := mvfderiv_comp_apply x ((G.regular.1 (J.map x)).mdifferentiableAt one_ne_zero)
    ((J.smooth x).mdifferentiableAt (by simp)) v
  have odd : G.F ∘ J.map = -G.F := funext hs.2.1
  rw [odd,mvfderiv_neg] at h
  exact h.symm

theorem LocalLimit.deformed_invariant (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) (hs : G.symmetric J)
    (x : M) (v w : SpatialTangent x) :
    (G.deformed hp).metric.inner (J.map x) (J.push x v) (J.push x w) =
      (G.deformed hp).metric.inner x v w := by
  have eq : data.metric.inner (J.map x) (J.push x v) (J.push x w) = data.metric.inner x v w :=
    J.metric x v w
  rw [G.deformed_inner,G.deformed_inner,G.height_even hs,eq,G.first_odd_differential hs,
    G.first_odd_differential hs,neg_mul_neg]

def LocalLimit.deformedReflection (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) (hs : G.symmetric J) : SheetReflection (G.deformed hp) where
  map := J.map
  twice := J.twice
  smooth := J.smooth
  metric := G.deformed_invariant hp hs
  tensor x v w := by
    rw [G.deformed_zero,G.deformed_zero]
    change (0:ℝ) = -(0:ℝ)
    exact neg_zero.symm

theorem LocalLimit.deformed_exchange (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) (hs : G.symmetric J) :
    (G.deformedReflection hp hs).Exchanges P.c P.b := hs.1

end JSPPenrose.FixedProfileJet.ExhaustionData
