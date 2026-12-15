import JSPPenrose.PhysicalTraceSupport
import JSPPenrose.LevelNormalExpansion

/-! The level covector, its metric square and its dual vector at a locally differentiable point. -/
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


open CompactFlatHessian IntrinsicFixedProfileSecondMap


open Exterior
variable {c : SmoothCoordinateChart M} {f : M → ℝ} {y : SpatialPoint}
  {s k : ℝ} {Ω D : Set M} {p : M}

open Matrix

theorem level_covector (hy : y ∈ c.chart.target)
    (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c.chart.symm y))
    (hreg : mvfderiv (I:=𝓡∂ 3) f (c.chart.symm y) ≠ 0) :
    grad (f ∘ c.chart.symm) y ≠ 0 := by
  intro e
  apply hreg
  have h (i : SpatialIndex) : mvfderiv (I:=𝓡∂ 3) f (c.chart.symm y) (c.coordinateBasis hy i) = 0 := by
    rw [← c.coordinateVector_eq_basis i hy,c.coordinateVector_derivative i hy hf]
    exact congrFun e i
  ext v
  rw [← (c.coordinateBasis hy).sum_repr v]
  simp only [map_sum,map_smul,h,smul_zero,Finset.sum_const_zero,zero_apply]

theorem level_dual (data : SmoothInitialData M) (hy : y ∈ c.chart.target)
    (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c.chart.symm y)) :
    data.gradient f (c.chart.symm y) =
      ∑ i, ((c.metricInCoordinates data y)⁻¹ *ᵥ grad (f ∘ c.chart.symm) y) i •
        c.coordinateVector i (c.chart.symm y) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let b := c.coordinateBasis hy
  have h (i : SpatialIndex) : b.repr (data.gradient f (c.chart.symm y)) i =
      ((c.metricInCoordinates data y)⁻¹ *ᵥ grad (f ∘ c.chart.symm) y) i := by
    rw [congrFun (MetricContraction.basis_repr_eq_inverse_gram b
      (data.gradient f (c.chart.symm y))) i,c.gram_coordinateBasis data hy]
    simp only [Matrix.mulVec,dotProduct,b,← c.coordinateVector_eq_basis]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ * data.metric.inner (c.chart.symm y) (data.gradient f (c.chart.symm y))
      (c.coordinateVector j (c.chart.symm y)) = _
    rw [data.gradient_pairing,c.coordinateVector_derivative j hy hf]
    rfl
  rw [← b.sum_repr (data.gradient f (c.chart.symm y))]
  simp only [h,b,← c.coordinateVector_eq_basis]

theorem level_norm (data : SmoothInitialData M) (hy : y ∈ c.chart.target)
    (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c.chart.symm y)) :
    data.tangentNorm (c.chart.symm y) (data.gradient f (c.chart.symm y)) =
      Real.sqrt (covSquare (c.metricInCoordinates data y)⁻¹ (grad (f ∘ c.chart.symm) y)) := by
  rw [SmoothInitialData.tangentNorm,data.gradient_pairing,level_dual data hy hf]
  simp only [map_sum,map_smul,smul_eq_mul,c.coordinateVector_derivative _ hy hf]
  rw [covSquare,dotProduct_comm]
  rfl

end JSPPenrose.FixedProfileJet.ExhaustionData
