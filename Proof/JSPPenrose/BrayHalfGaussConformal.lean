import JSPPenrose.SurfaceConformalCurvature

/-! Intrinsic Gauss transformation from SurfaceConformalIntrinsic for the local archive. -/
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Matrix Set
open scoped BigOperators ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem brayHalfChartMetric_conformal (surface : EmbeddedSurface M S)
    (original transformed : SmoothInitialData M) (factor : S → ℝ) (center : S)
    (hmetric : ∀ point first second,
      surface.inducedMetric transformed point first second =
        Real.exp (2 * factor point) * surface.inducedMetric original point first second) :
    surface.surfaceChartMetric transformed center =
      SurfaceCalculus.conformalMetric (surface.surfaceChartMetric original center)
        (factor ∘ (chartAt SurfacePoint center).symm) := by
  funext coordinate first second
  change surface.inducedMetric transformed ((chartAt SurfacePoint center).symm coordinate)
      ((trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).symmL ℝ
        ((chartAt SurfacePoint center).symm coordinate) (EuclideanSpace.basisFun (Fin 2) ℝ first))
      ((trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).symmL ℝ
        ((chartAt SurfacePoint center).symm coordinate) (EuclideanSpace.basisFun (Fin 2) ℝ second)) =
    Real.exp (2 * factor ((chartAt SurfacePoint center).symm coordinate)) *
      surface.inducedMetric original ((chartAt SurfacePoint center).symm coordinate)
        ((trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).symmL ℝ
          ((chartAt SurfacePoint center).symm coordinate) (EuclideanSpace.basisFun (Fin 2) ℝ first))
        ((trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).symmL ℝ
          ((chartAt SurfacePoint center).symm coordinate) (EuclideanSpace.basisFun (Fin 2) ℝ second))
  exact hmetric _ _ _

theorem brayHalfGaussCurvature_conformal (surface : EmbeddedSurface M S)
    (original transformed : SmoothInitialData M) (factor : S → ℝ)
    (hfactor : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ factor)
    (hmetric : ∀ point first second,
      surface.inducedMetric transformed point first second =
        Real.exp (2 * factor point) * surface.inducedMetric original point first second)
    (point : S) :
    surface.gaussCurvature transformed point =
      Real.exp (-(2 * factor point)) *
        (surface.gaussCurvature original point - surface.surfaceLaplacian original factor point) := by
  let chart := chartAt SurfacePoint point
  let coordinate := chart point
  have hsource : point ∈ chart.source := mem_chart_source SurfacePoint point
  have htarget : coordinate ∈ chart.target := chart.map_source hsource
  have hroundtrip : chart.symm coordinate = point := chart.left_inv hsource
  have hextended : coordinate ∈ (extChartAt (𝓡 2) point).target := by
    rwa [surfaceChart_target_eq point]
  have hinverse : ContMDiffAt 𝓘(ℝ, SurfacePoint) (𝓡 2) ∞ chart.symm coordinate :=
    (contMDiffOn_chart_symm (I := 𝓡 2) (x := point) (n := ∞)).contMDiffAt
      (chart.open_target.mem_nhds htarget)
  have hfactorCoordinate : ContDiffAt ℝ ∞ (factor ∘ chart.symm) coordinate :=
    (hfactor.contMDiffAt.comp coordinate hinverse).contDiffAt
  have hconformal := SurfaceCalculus.conformalMetric_gaussCurvature
    (surface.surfaceChartMetric_contDiffAt original point htarget) hfactorCoordinate
    (surface.surfaceChartMetric_posDef original point htarget).det_pos.ne'
    (surface.surfaceChartMetric_symmetric original point)
  rw [← surface.brayHalfChartMetric_conformal original transformed factor point hmetric] at hconformal
  have horiginal := surface.gaussCurvature_eq_coordinates original point htarget
  have htransformed := surface.gaussCurvature_eq_coordinates transformed point htarget
  have hlaplacian := surface.surfaceLaplacian_eq_coordinates original point factor hfactor hextended
  change surface.surfaceLaplacian original factor (chart.symm coordinate) =
    SurfaceCalculus.coordinateLaplacian (surface.surfaceChartMetric original point)
      (factor ∘ chart.symm) coordinate at hlaplacian
  rw [hroundtrip] at horiginal htransformed hlaplacian
  simpa only [Function.comp_apply, hroundtrip, ← horiginal, ← htransformed, ← hlaplacian]
    using hconformal

end

end JSPPenrose.EmbeddedSurface
