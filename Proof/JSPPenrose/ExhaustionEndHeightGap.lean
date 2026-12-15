import JSPPenrose.ExhaustionClosedSlope
import JSPPenrose.EndHeightGap

/-! Exponential agreement of the implicit height with the second field on the closed cuts and on the classical limit. -/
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

theorem end_cut_height_gap (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M))) :
    ∃ C > (0:ℝ), ∃ d > (0:ℝ), ∃ r > (0:ℝ), ∃ L : ℝ,
      ∀ u : P.Solution, L ≤ u.r → ∀ x : SpatialPoint, r < ‖x‖ → ‖x‖ ≤ u.r →
      u.Z (e.chart.symm x) - truncationHeight data (P.cut u.r) u.F u.Z P.n P.positive (e.chart.symm x)
        ∈ Icc (0:ℝ) (C * Real.exp (-(d*‖x‖))) := by
  obtain ⟨C,hC,d,hd,r,hr,L,bd⟩ := P.end_cut_slope e he
  refine ⟨(Real.exp 1)^2*(C : ℝ)^2/8,by positivity,2*d,by positivity,r,hr,L,?_⟩
  intro u hu x hx hxr
  exact EndBarrier.height_gap_exponential P.positive _ _ (data.tangentNorm_nonneg _ _) (bd u hu x hx hxr)

variable {P}

theorem LocalLimit.end_height_gap (G : P.LocalLimit) (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M))) :
    ∃ C > (0:ℝ), ∃ d > (0:ℝ), ∃ r > (0:ℝ), ∀ x : SpatialPoint, r < ‖x‖ →
      G.Z (e.chart.symm x) - P.height G.F G.Z (e.chart.symm x)
        ∈ Icc (0:ℝ) (C * Real.exp (-(d*‖x‖))) := by
  obtain ⟨C,hC,d,hd,r,hr,bd⟩ := G.end_slope e he
  refine ⟨(Real.exp 1)^2*(C : ℝ)^2/8,by positivity,2*d,by positivity,r,hr,?_⟩
  intro x hx
  exact EndBarrier.height_gap_exponential P.positive _ _ (data.tangentNorm_nonneg _ _) (bd x hx)

end JSPPenrose.FixedProfileJet.ExhaustionData
