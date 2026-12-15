import JSPPenrose.ExhaustionQuadraticSign
import JSPPenrose.DeformationMomentumBound

/-! An intrinsic lower bound for the scalar curvature after rescaling, with the trace and source costs displayed explicitly. -/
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

open Deformation

def constraintMargin (data : SmoothInitialData M) (p : M) :=
  data.intrinsicEnergyDensity p - Real.sqrt (data.intrinsicMomentumNormSq p)

variable {P}

def LocalLimit.traceCost (G : P.LocalLimit) (p : M) : ℝ :=
  |P.τ * G.F p * data.intrinsicTrace data.secondFundamentalForm p|

theorem LocalLimit.curvature_lower (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {x : SpatialPoint} (hx : x ∈ c.chart.target) :
    let p := c.chart.symm x
    constraintMargin data p - G.traceCost p - P.ρ p ≤
      Real.exp (4 * P.height G.F G.Z p) * coordinateScalarCurvature (P.physical c G.F G.Z) x / 2 := by
  intro p
  let S := G.system c
  have h : S.Matches x := G.system_patch hp c hx
  have m := (abs_le.mp h.momentum_le).1
  have q : 0 ≤ (1-P.δ) * (S.Q x + along S.s S.F x) :=
    mul_nonneg (by linarith only [P.hδ.2])
      (add_nonneg (G.system_Q_nonneg c hx) (h.capillary_nonneg P.hτ.le))
  have ha := le_abs_self (P.τ * G.F p * JSPPenrose.tensorTrace S.g S.K x)
  have hL := G.nonnegative_loss hp c hx
  have hm : constraintMargin data p =
      energyDensity S.g S.K x - Real.sqrt (momentumNormSq S.g S.K x) := by
    unfold constraintMargin p
    rw [c.intrinsicEnergyDensity_eq_coordinates data hx,c.intrinsicMomentumNormSq_eq_coordinates data hx]
    rfl
  have ht : G.traceCost p = |P.τ * G.F p * JSPPenrose.tensorTrace S.g S.K x| := by
    unfold traceCost p
    rw [c.intrinsicTrace_eq_coordinates data data.secondFundamentalForm hx,
      c.tensorComponents_secondFundamentalForm data]
    rfl
  rw [hm,ht,G.curvature_equation hp c hx]
  unfold S p at *
  linarith only [m,q,ha,hL]

theorem LocalLimit.curvature_nonneg (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {x : SpatialPoint} (hx : x ∈ c.chart.target)
    (budget : G.traceCost (c.chart.symm x) + P.ρ (c.chart.symm x) ≤
      constraintMargin data (c.chart.symm x)) :
    0 ≤ coordinateScalarCurvature (P.physical c G.F G.Z) x := by
  have h := G.curvature_lower hp c hx
  have hn : 0 ≤ Real.exp (4 * P.height G.F G.Z (c.chart.symm x)) *
      coordinateScalarCurvature (P.physical c G.F G.Z) x := by
    linarith only [budget,h]
  exact nonneg_of_mul_nonneg_right hn (Real.exp_pos _)

end JSPPenrose.FixedProfileJet.ExhaustionData
