import JSPPenrose.TraceIntrinsicProjection

/-! Identification of the signed coordinate expansion with geometric level mean curvature plus the signed tangential trace. -/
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

theorem chartExpansion_shift (data : SmoothInitialData M) (c : SmoothCoordinateChart M)
    (s : ℝ) (φ : SpatialPoint → ℝ) (a : ℝ) (y : SpatialPoint) :
    chartExpansion data c s (fun z => φ z - a) y = chartExpansion data c s φ y := by
  have hd (i : SpatialIndex) : partialDerivative i (fun z => φ z - a) = partialDerivative i φ := by
    funext z
    unfold partialDerivative
    rw [fderiv_sub_const]
  have hg : grad (fun z => φ z - a) y = grad φ y := funext fun i => congrFun (hd i) y
  have hh : coordinateHessian (c.metricInCoordinates data) (fun z => φ z - a) y =
      coordinateHessian (c.metricInCoordinates data) φ y := by
    ext i j
    simp only [coordinateHessian,hd]
  rw [chartExpansion,levelTest,hg,hh]
  rfl

theorem chartExpansion_intrinsic (data : SmoothInitialData M) (s : ℝ)
    (hy : y ∈ c.chart.target) (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 f (c.chart.symm y)) :
    chartExpansion data c s (f ∘ c.chart.symm) y =
      data.levelMeanCurvature f (c.chart.symm y) + s * data.levelTensorTrace f (c.chart.symm y) := by
  have hd := hf.mdifferentiableAt (by norm_num)
  have he : c.tensorInCoordinates data y = c.tensorComponents data.secondFundamentalForm y := rfl
  rw [chartExpansion,levelTest,tangentialValue,trace_sign,he,← hessian_components data hy hf,
    level_tangent_trace data _ hy hd,level_tangent_trace data _ hy hd,add_zero,← level_norm data hy hd]
  rw [SmoothInitialData.levelMeanCurvature,SmoothInitialData.levelTensorTrace,
    SmoothInitialData.laplacian,div_eq_mul_inv]
  ring

end JSPPenrose.FixedProfileJet.ExhaustionData
