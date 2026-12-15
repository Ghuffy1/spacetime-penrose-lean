import JSPPenrose.CurveFlowGerm
import JSPPenrose.StaticIsotropic
import JSPPenrose.CoordinateDrift

/-! Constant coordinate vectors, coordinate representation of the field and the metric pairing. -/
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

def Regular (V : SpatialVectorField M) :=
  ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => TotalSpace.mk' SpatialPoint x (V x))

def frame (v : SpatialPoint) : SpatialVectorField M :=
  VectorField.mpullback (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) c.chart (constantSpatialVector v)

lemma frame_reg (v : SpatialPoint) (hp : p ∈ c.chart.source) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun z => TotalSpace.mk' SpatialPoint z (frame c v z)) p :=
  (constantSpatialVector_smooth v (c.chart p)).mpullback_vectorField_preimage
    (c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds hp))
    (c.chartDifferential_isInvertible hp) (by simp)

lemma frame_at (v : SpatialPoint) (hy : y ∈ c.chart.target) :
    frame c v (c.chart.symm y) = c.inverseDifferential y v := by
  change (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) c.chart (c.chart.symm y)).inverse v = _
  apply (c.chartDifferential_isInvertible (c.chart.map_target hy)).inverse_apply_eq.mpr
  exact (congrArg (fun derivative => derivative v) (c.chart_differentiable.comp_symm_deriv hy)).symm

lemma coord_smooth (h : Regular V) (hy : y ∈ c.chart.target) :
    ContDiffAt ℝ ∞ (c.vectorInCoordinates V) y := by
  have hp := c.chart.map_target hy
  have hd := (c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds hp)).mvfderiv
    (h _) (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))
  have hc := hd.comp y (c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds hy))
  exact contMDiffAt_iff_contDiffAt.mp hc

def matrixL : CovariantTensor →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint :=
  (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.toContinuousLinearMap

def form (y : SpatialPoint) : SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ :=
  (innerSL ℝ).comp (matrixL (c.metricInCoordinates g y))

lemma form_at (y v w : SpatialPoint) : form c g y v w =
    g.metric.inner (c.chart.symm y) (c.inverseDifferential y v) (c.inverseDifferential y w) := by
  rw [g.metric.symm, c.metric_pairing_inverseDifferential]
  exact real_inner_comm w (matrixL (c.metricInCoordinates g y) v)

lemma form_smooth (hy : y ∈ c.chart.target) : ContDiffAt ℝ ∞ (form c g) y := by
  have hf := matrixL.contDiff.contDiffAt.comp y (c.metricInCoordinates_contDiffAt g hy)
  exact contDiffAt_const.clm_comp hf

end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
