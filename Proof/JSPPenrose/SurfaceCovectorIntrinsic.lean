import JSPPenrose.SurfaceCovectorOperator
import JSPPenrose.SurfaceVectorDivergenceCoordinates
import JSPPenrose.SurfaceCurvatureCoordinates
import JSPPenrose.SurfaceGroundState

/-!
The coordinate covector operator is the intrinsic surface drift operator
when the covector is the metric dual of the actual surface field.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem surfaceVectorCovector_normSq (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (field : SurfaceVectorField S)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    SurfaceCalculus.covectorNormSq (surface.surfaceChartMetric data center)
        (surface.surfaceVectorCovector data center field) coordinate =
      surface.inducedMetric data ((chartAt SurfacePoint center).symm coordinate)
        (field ((chartAt SurfacePoint center).symm coordinate))
        (field ((chartAt SurfacePoint center).symm coordinate)) := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  have hinner := MetricContraction.inner_eq_inverse_gram (surfaceCoordinateBasis center hcoordinate)
    (field ((chartAt SurfacePoint center).symm coordinate))
    (field ((chartAt SurfacePoint center).symm coordinate))
  change surface.inducedMetric data ((chartAt SurfacePoint center).symm coordinate)
    (field ((chartAt SurfacePoint center).symm coordinate))
    (field ((chartAt SurfacePoint center).symm coordinate)) = _ at hinner
  rw [surface.surfaceChartMetric_gram data center hcoordinate] at hinner
  simpa only [SurfaceCalculus.covectorNormSq, surfaceVectorCovector,
    ← surfaceCoordinateVector_eq_basis center hcoordinate] using! hinner.symm

theorem surfaceVectorCovector_derivativePairing (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (field : SurfaceVectorField S)
    (function : S → ℝ) {coordinate : SurfacePoint}
    (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target)
    (hfunction : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) function
      ((chartAt SurfacePoint center).symm coordinate)) :
    SurfaceCalculus.covectorDerivativePairing (surface.surfaceChartMetric data center)
        (surface.surfaceVectorCovector data center field) (function ∘ (chartAt SurfacePoint center).symm)
        coordinate =
      surface.inducedMetric data ((chartAt SurfacePoint center).symm coordinate)
        (field ((chartAt SurfacePoint center).symm coordinate))
        (surface.surfaceGradient data function ((chartAt SurfacePoint center).symm coordinate)) := by
  change (∑ first, ∑ second, (surface.surfaceChartMetric data center coordinate)⁻¹ first second *
    SurfaceCalculus.partialDerivative first (function ∘ (chartAt SurfacePoint center).symm) coordinate *
      surface.surfaceVectorCovector data center field coordinate second) = _
  rw [← surface.surfaceVectorCovector_pairing data center field function hcoordinate hfunction,
    surface.inducedMetric_symmetric, surface.surfaceGradient_pairing]

theorem surfaceDriftOperator_eq_covectorOperator (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (field : SurfaceVectorField S)
    (function : S → ℝ)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    surface.surfaceDriftOperator data (surface.gaussCurvature data) field function
        ((chartAt SurfacePoint center).symm coordinate) =
      SurfaceCalculus.covectorOperator (surface.surfaceChartMetric data center)
        (surface.surfaceVectorCovector data center field) (function ∘ (chartAt SurfacePoint center).symm)
        coordinate := by
  have hext : coordinate ∈ (extChartAt (𝓡 2) center).target := by
    rwa [surfaceChart_target_eq center]
  unfold surfaceDriftOperator SurfaceCalculus.covectorOperator
  erw [surface.surfaceLaplacian_eq_coordinates data center function hfunction hext,
    surface.gaussCurvature_eq_coordinates data center hcoordinate,
    surface.surfaceDivergence_eq_covectorDivergence data center field hfield hcoordinate,
    ← surface.surfaceVectorCovector_normSq data center field hcoordinate,
    ← surface.surfaceVectorCovector_derivativePairing data center field function hcoordinate
      (hfunction.mdifferentiableAt (by simp))]
  rfl

end

end JSPPenrose.EmbeddedSurface
