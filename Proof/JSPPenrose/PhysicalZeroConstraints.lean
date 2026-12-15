import JSPPenrose.PhysicalIntrinsicEnds
import JSPPenrose.IntegrableConstraints

/-! The zero tensor gives the intrinsic time-symmetric constraint densities on an interior manifold. -/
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

local instance PhysicalZeroConstraintsMeas : MeasurableSpace M := borel M
local instance PhysicalZeroConstraintsBorel : BorelSpace M := ⟨rfl⟩
variable {P}

omit [T2Space M] in
theorem time_symmetric_constraints (hz : ∀ p, data.secondFundamentalForm p = 0)
    (p : M) (hi : (𝓡∂ 3).IsInteriorPoint p) :
    data.intrinsicEnergyDensity p = data.scalarCurvature p / 2 ∧
      data.intrinsicMomentumNormSq p = 0 := by
  obtain ⟨c,_,_,_,src,_,_,_⟩ := exists_slope_aligned_normal_chart data
    (fun _ : M => (0:ℝ)) p hi mdifferentiableAt_const
  have ht : c.tensorInCoordinates data = zeroTensorField := by
    ext x i j
    rw [tensorInCoordinates,hz]
    rfl
  have hx := c.chart.map_source src
  have he := c.intrinsicEnergyDensity_eq_coordinates data hx
  have hm := c.intrinsicMomentumNormSq_eq_coordinates data hx
  rw [ht,energyDensity_timeSymmetric,← c.scalarCurvature_eq_coordinates data hx,
    c.chart.left_inv src] at he
  rw [ht,momentumNormSq_timeSymmetric,c.chart.left_inv src] at hm
  exact ⟨he,hm⟩

theorem time_symmetric_integrability (hz : ∀ p, data.secondFundamentalForm p = 0)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (hp : ∀ p, 0 ≤ data.scalarCurvature p) (hs : Integrable data.scalarCurvature data.volume) :
    data.SatisfiesDominantEnergyCondition ∧ data.HasIntegrableConstraints := by
  have h := fun p => time_symmetric_constraints hz p (hi p)
  have he : data.intrinsicEnergyDensity = fun p => data.scalarCurvature p / 2 :=
    funext fun p => (h p).1
  have hm : data.intrinsicMomentumNorm = fun _ => (0:ℝ) := by
    funext p
    rw [SmoothInitialData.intrinsicMomentumNorm,(h p).2,Real.sqrt_zero]
  refine ⟨fun p => ?_,?_,?_⟩
  · rw [SmoothInitialData.intrinsicDominantEnergyAt,(h p).2,Real.sqrt_zero,(h p).1]
    exact div_nonneg (hp p) (by norm_num)
  · rw [he]
    exact hs.div_const _
  · rw [hm]
    exact integrable_zero _ _ _

end JSPPenrose.FixedProfileJet.ExhaustionData
