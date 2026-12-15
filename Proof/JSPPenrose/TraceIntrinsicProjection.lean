import JSPPenrose.TraceProjectedTrace
import JSPPenrose.TraceCoordinates

/-! The coordinate contraction by the projection is the intrinsic tangential trace of any bilinear form. -/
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

theorem level_pairing (data : SmoothInitialData M) (B : IntrinsicTensorField M)
    (hy : y ∈ c.chart.target) (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c.chart.symm y)) :
    let v := (c.metricInCoordinates data y)⁻¹ *ᵥ grad (f ∘ c.chart.symm) y
    B (c.chart.symm y) (data.gradient f (c.chart.symm y)) (data.gradient f (c.chart.symm y)) =
      ∑ i, ∑ j, v i * (v j * c.tensorComponents B y i j) := by
  intro v
  simp only [level_dual data hy hf,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,
    Finset.mul_sum,c.coordinateVector_in_chart _ hy]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [v,SmoothCoordinateChart.tensorComponents]
  ring

theorem level_tangent_trace (data : SmoothInitialData M) (B : IntrinsicTensorField M)
    (hy : y ∈ c.chart.target) (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c.chart.symm y)) :
    tensorTrace (tangentMatrix (c.metricInCoordinates data y)⁻¹ (grad (f ∘ c.chart.symm) y) 0)
        (c.tensorComponents B y) =
      data.intrinsicTrace B (c.chart.symm y) -
        B (c.chart.symm y) (data.unitGradient f (c.chart.symm y)) (data.unitGradient f (c.chart.symm y)) := by
  rw [projected_trace _ (c.metricInCoordinates_posDef data hy).inv,
    c.intrinsicTrace_eq_coordinates data _ hy]
  simp only [SmoothInitialData.unitGradient,map_smul,smul_apply,smul_eq_mul,
    level_pairing data B hy hf,level_norm data hy hf]
  rfl

theorem hessian_components (data : SmoothInitialData M)
    (hy : y ∈ c.chart.target) (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 f (c.chart.symm y)) :
    c.tensorComponents (data.hessianTensor f) y =
      coordinateHessian (c.metricInCoordinates data) (f ∘ c.chart.symm) y := by
  ext i j
  simp only [SmoothCoordinateChart.tensorComponents,← c.coordinateVector_in_chart _ hy,
    c.hessianTensor_eq_coordinates_of_contMDiffAt_two data f _ _ hy hf]

end JSPPenrose.FixedProfileJet.ExhaustionData
