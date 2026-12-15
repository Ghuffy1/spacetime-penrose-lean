import JSPPenrose.FlowChartBracket
import JSPPenrose.FiniteCoordinateLaplacian

/-! Coordinate differential identity for the metric under a dilation field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow

universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]


open SmoothInitialData FiberBundle
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable (c : SmoothCoordinateChart M) (g : SmoothInitialData M)
  {V : SpatialVectorField M} {y : SpatialPoint} {p : M}

open ContinuousLinearMap

lemma form_scalar (hy : y ∈ c.chart.target) (v w u : SpatialPoint) :
    fderiv ℝ (fun z => form c g z v w) y u = fderiv ℝ (form c g) y u v w := by
  have h := (form_smooth c g hy).differentiableAt (by simp)
  rw [fderiv_clm_apply (h.clm_apply (differentiableAt_const v)) (differentiableAt_const w),
    fderiv_clm_apply h (differentiableAt_const v)]
  simp

lemma form_deriv (hy : y ∈ c.chart.target) (V : SpatialVectorField M) (v w : SpatialPoint) :
    fderiv ℝ (form c g) y (c.vectorInCoordinates V y) v w =
      mvfderiv (I := 𝓡∂ 3) (fun x => g.metric.inner x (frame c v x) (frame c w x))
        (c.chart.symm y) (V (c.chart.symm y)) := by
  have hp := c.chart.map_target hy
  have h := SmoothInitialData.tensorEvaluation_mdifferentiableAt
    (g.metric.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    ((frame_reg c v hp).mdifferentiableAt (by simp))
    ((frame_reg c w hp).mdifferentiableAt (by simp))
  have he : (fun z => form c g z v w) =ᶠ[𝓝 y]
      (fun x => g.metric.inner x (frame c v x) (frame c w x)) ∘ c.chart.symm := by
    filter_upwards [c.chart.open_target.mem_nhds hy] with z hz
    rw [form_at,Function.comp_apply,frame_at c v hz, frame_at c w hz]
  rw [← form_scalar c g hy, he.fderiv_eq,
    c.scalar_derivative_vectorInCoordinates_of_mdifferentiableAt _ V hy h]

def Homothetic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → E)
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (z : E) : Prop :=
  ∀ v w : E, fderiv ℝ G z (F z) v w + G z (fderiv ℝ F z v) w +
    G z v (fderiv ℝ F z w) = 2 * G z v w

theorem homothetic (h : Regular V) (he : Infinitesimal g V) (hy : y ∈ c.chart.target) :
    Homothetic (c.vectorInCoordinates V) (form c g) y := by
  intro v w
  have hp := c.chart.map_target hy
  have ht := g.connection_metricDerivative_zero (V (c.chart.symm y))
    ((frame_reg c v hp).mdifferentiableAt (by simp))
    ((frame_reg c w hp).mdifferentiableAt (by simp))
  unfold tensorDerivativeOnFields at ht
  rw [frame_connection c g h he v hy,frame_connection c g h he w hy,
    frame_at c v hy,frame_at c w hy,map_sub,sub_apply,map_sub] at ht
  rw [form_deriv c g hy,form_at,form_at,form_at]
  linarith only [ht]

end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
