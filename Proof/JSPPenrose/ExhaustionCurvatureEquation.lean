import JSPPenrose.ExhaustionFluxMatch
import JSPPenrose.DeformationSourceIdentity

/-! Substitution of the classical second equation into the local curvature formula for the actual rescaled metric. -/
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
variable {P}

theorem LocalLimit.system_bulk (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    {x : SpatialPoint} (hx : x ∈ c.chart.target) :
    let p := c.chart.symm x
    P.chartBulk c G.F G.Z x =
      (G.system c).bulk P.δ P.ε P.size (P.ρ p) (P.weight 4 p) (P.weight (2*P.β) p) P.penalty x := by
  intro p
  unfold Deformation.System.bulk
  rw [G.system_jet c hx]
  rfl

theorem LocalLimit.curvature_equation (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {x : SpatialPoint} (hx : x ∈ c.chart.target) :
    let p := c.chart.symm x
    let S := G.system c
    Real.exp (4 * P.height G.F G.Z p) * coordinateScalarCurvature (P.physical c G.F G.Z) x / 2 =
      energyDensity S.g S.K x + momentum S.g S.K S.s x +
        (1-P.δ) * (S.Q x + along S.s S.F x) -
        P.τ * G.F p * JSPPenrose.tensorTrace S.g S.K x - P.ρ p +
        S.loss P.ε P.size (P.weight 4 p) (P.weight (2*P.β) p) P.penalty x := by
  intro p S
  have reg : ∀ᶠ y in 𝓝 x, S.Matches y := by
    filter_upwards [c.chart.open_target.mem_nhds hx] with y hy
    exact G.system_patch hp c hy
  exact Deformation.System.source_identity reg P.δ P.ε P.size (P.ρ p)
    (P.weight 4 p) (P.weight (2*P.β) p) P.penalty
    ((G.system_div hp c hx).trans (G.system_bulk c hx))

theorem LocalLimit.nonnegative_loss (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {x : SpatialPoint} (hx : x ∈ c.chart.target) :
    let p := c.chart.symm x
    0 ≤ (G.system c).loss P.ε P.size (P.weight 4 p) (P.weight (2*P.β) p) P.penalty x := by
  intro p
  obtain ⟨_,h₀,h₁⟩ := P.weights.2.2.2 p
  exact (G.system_patch hp c hx).loss_nonneg P.ε P.nonneg h₀.1 h₁.1 (fun t => (P.range t).1)

end JSPPenrose.FixedProfileJet.ExhaustionData
