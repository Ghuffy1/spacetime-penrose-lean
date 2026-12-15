import JSPPenrose.SupportCollarComparison

/-! A regular coordinate leaf gives a regular intrinsic level with the same signed expansion. -/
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

variable {E K : Set M} {φ : SpatialPoint → ℝ}

theorem intrinsic_chart_leaf (data : SmoothInitialData M) (s : ℝ) (hy : y ∈ c.chart.target)
    (hφ : ContDiffAt ℝ 2 φ y) (hv : grad φ y ≠ 0) :
    let f := φ ∘ c.chart
    let p := c.chart.symm y
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 f p ∧ mvfderiv (I:=𝓡∂ 3) f p ≠ 0 ∧
      data.levelMeanCurvature f p + s * data.levelTensorTrace f p = chartExpansion data c s φ y := by
  intro f p
  have hf : (f ∘ c.chart.symm) =ᶠ[𝓝 y] φ := by
    filter_upwards [c.chart.open_target.mem_nhds hy] with z hz
    exact congrArg φ (c.chart.right_inv hz)
  have hc := c.scalar_contMDiffAt_of_coordinate_contDiffAt f hy (hφ.congr_of_eventuallyEq hf)
  refine ⟨hc,?_,?_⟩
  · intro hd
    apply hv
    funext i
    rw [show grad φ y i = partialDerivative i φ y from rfl,
      ← partialDerivative_congr hf,← c.coordinateVector_derivative i hy
        (hc.mdifferentiableAt (by norm_num)),hd]
    rfl
  · unfold p
    rw [← chartExpansion_intrinsic data s hy hc]
    exact test_germ EventuallyEq.rfl rfl hf s

end JSPPenrose.FixedProfileJet.ExhaustionData
