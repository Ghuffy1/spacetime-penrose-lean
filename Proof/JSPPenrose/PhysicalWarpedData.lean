import JSPPenrose.PhysicalRankOne
import JSPPenrose.ConformalData

/-! An intrinsic smooth Riemannian metric for the graph, with its exact coordinate expression. -/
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

variable {c : SmoothCoordinateChart M} {f : M → ℝ} {y : SpatialPoint} {p : M}


def warpedInner (data : SmoothInitialData M) (f a : M → ℝ) : IntrinsicTensorField M :=
  fun p => data.metric.inner p + a p ^ 2 • firstSquare f p

theorem warpedInner_apply (data : SmoothInitialData M) (f a : M → ℝ)
    (p : M) (v w : SpatialTangent p) :
    warpedInner data f a p v w = data.metric.inner p v w +
      a p ^ 2 * (mvfderiv (I:=𝓡∂ 3) f p v * mvfderiv (I:=𝓡∂ 3) f p w) := rfl

theorem warpedInner_le (data : SmoothInitialData M) (f a : M → ℝ) (p : M) (v : SpatialTangent p) :
    data.metric.inner p v v ≤ warpedInner data f a p v v := by
  rw [warpedInner_apply]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (mul_self_nonneg _))

set_option synthInstance.maxHeartbeats 190000 in
def warpedData (data : SmoothInitialData M) (f a : M → ℝ)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) (⊤:ℕ∞) f)
    (ha : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) (⊤:ℕ∞) a) : SmoothInitialData M where
  metric := {
    inner := warpedInner data f a
    symm p v w := by
      rw [warpedInner_apply,warpedInner_apply,data.metric.symm p v w,mul_comm (mvfderiv (I:=𝓡∂ 3) f p v)]
    pos p v hv := (data.metric.pos p v hv).trans_le (warpedInner_le data f a p v)
    isVonNBounded p := (data.metric.isVonNBounded p).subset
      (fun v hv => lt_of_le_of_lt (warpedInner_le data f a p v) hv)
    contMDiff := data.metric.contMDiff.add_section ((ha.pow 2).smul_section (firstSquare_smooth hf))
  }
  secondFundamentalForm := 0
  tensor_symmetric p v w := rfl
  tensor_smooth := by
    intro x
    apply smooth_spatial_form
    exact fun _ _ _ _ => contMDiffAt_const
  compact_boundary := data.compact_boundary

theorem warped_metric_chart (a : M → ℝ)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) (⊤:ℕ∞) f)
    (ha : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) (⊤:ℕ∞) a) (hy : y ∈ c.chart.target) :
    c.metricInCoordinates (warpedData data f a hf ha) y =
      WarpedGraph.metric (c.metricInCoordinates data) (a ∘ c.chart.symm) (f ∘ c.chart.symm) y := by
  have eq (i) : partialDerivative i (f ∘ c.chart.symm) y =
      mvfderiv (I:=𝓡∂ 3) f (c.chart.symm y) (c.inverseDifferential y (spatialDirection i)) := by
    have h := mvfderiv_comp_apply y ((hf _).mdifferentiableAt (by simp))
      (c.chart_differentiable.mdifferentiableAt_symm hy) (spatialDirection i)
    rw [mvfderiv_eq_fderiv] at h
    exact h
  ext i j
  change warpedInner data f a (c.chart.symm y)
    (c.inverseDifferential y (spatialDirection i)) (c.inverseDifferential y (spatialDirection j)) = _
  rw [warpedInner_apply]
  simp only [WarpedGraph.metric,Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,
    smul_eq_mul,eq,Function.comp_apply,metricInCoordinates]

end JSPPenrose.FixedProfileJet.ExhaustionData
