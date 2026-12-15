module

public import JSPPenrose.ShearedInteriorChart
public import JSPPenrose.BoundaryScalarFlux

/-!
Local smoothness of the actual pullback metric through the original
boundary, with the full derivative of the chosen coordinate change.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold Matrix Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

namespace JSPPenrose.BoundaryShear

theorem shearDerivative_contDiffAt {dimension : ℕ} (normal : Fin dimension)
    {coefficient : CoordinateSpace dimension → CoordinateSpace dimension}
    {point : CoordinateSpace dimension} (hcoefficient : ContDiffAt ℝ ∞ coefficient point) :
    ContDiffAt ℝ ∞ (shearDerivative normal coefficient) point := by
  have hderivative := hcoefficient.fderiv_right (m := ∞) (by simp)
  have hheight : ContDiffAt ℝ ∞ (fun other : CoordinateSpace dimension => other normal) point :=
    contDiffAt_piLp_apply 2
  have hrank := (contDiffAt_const : ContDiffAt ℝ ∞
    (fun _ : CoordinateSpace dimension => (EuclideanSpace.proj normal : CoordinateSpace dimension →L[ℝ] ℝ))
    point).smulRight hcoefficient
  exact (contDiffAt_const.add (hheight.smul hderivative)).add hrank

end JSPPenrose.BoundaryShear

namespace JSPPenrose.BoundaryPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem pulledBackBoundaryMetric_contDiffWithinAt
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (coefficient : SpatialPoint → SpatialPoint) (hnormal : ∀ point, coefficient point 0 = 0)
    {point : SpatialPoint} (hcoefficient : ContDiffAt ℝ ∞ coefficient point)
    (htarget : BoundaryShear.shearMap 0 coefficient point ∈
      (extChartAt (𝓡∂ 3) center.val).target) :
    ContDiffWithinAt ℝ ∞
      (BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data))
      (range (𝓡∂ 3)) point := by
  have hmetric : ContDiffWithinAt ℝ ∞ (metricInBoundaryCoordinates center data)
      (range (𝓡∂ 3)) (BoundaryShear.shearMap 0 coefficient point) :=
    (metricInBoundaryCoordinates_contDiffOn center data _ htarget).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin_of_mem htarget)
  have hcomposed := hmetric.comp point
    (BoundaryShear.shearMap_contDiffAt 0 hcoefficient).contDiffWithinAt
    (shearMap_preserves_halfSpace coefficient hnormal)
  have hderivative := BoundaryShear.shearDerivative_contDiffAt 0 hcoefficient
  have hentry (row column : SpatialIndex) : ContDiffWithinAt ℝ ∞
      (fun other => BoundaryShear.derivativeMatrix (BoundaryShear.shearDerivative 0 coefficient other)
        row column) (range (𝓡∂ 3)) point := by
    simp only [BoundaryShear.derivativeMatrix_apply]
    exact (contDiffAt_piLp_apply 2).comp_contDiffWithinAt point
      (hderivative.clm_apply contDiffAt_const).contDiffWithinAt
  apply contDiffWithinAt_pi.mpr
  intro row
  apply contDiffWithinAt_pi.mpr
  intro column
  simp only [BoundaryShear.pulledBackMetric, Matrix.mul_apply, Matrix.transpose_apply]
  apply ContDiffWithinAt.sum
  intro second _
  apply ContDiffWithinAt.mul
  · apply ContDiffWithinAt.sum
    intro first _
    exact (hentry first row).mul
      ((tensorEntryMap first second).contDiff.contDiffAt.comp_contDiffWithinAt point hcomposed)
  · exact hentry second column

theorem pulledBackBoundaryMetric_posDef
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (coefficient : SpatialPoint → SpatialPoint) {point : SpatialPoint}
    (htarget : BoundaryShear.shearMap 0 coefficient point ∈
      (extChartAt (𝓡∂ 3) center.val).target)
    (hderivative : Function.Injective (BoundaryShear.shearDerivative 0 coefficient point)) :
    (BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data) point).PosDef :=
  BoundaryShear.pulledBackMetric_posDef 0 coefficient (metricInBoundaryCoordinates center data)
    point (metricInBoundaryCoordinates_posDef center data htarget) hderivative

end JSPPenrose.BoundaryPoint
