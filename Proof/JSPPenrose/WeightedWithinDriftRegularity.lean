import JSPPenrose.WeightedWithinCoordinates
import JSPPenrose.CoordinateDriftIntegral
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Finite within regularity of the original vector field passes to
its density-weighted coordinate drift. -/



namespace JSPPenrose.SmoothCoordinateChart

noncomputable section
set_option maxHeartbeats 1400000

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem weightedDrift_contDiffWithinAt_of_inverse_mapsTo
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {order : ℕ∞ω} (horder : order ≤ ∞)
    (region : Set M) (coordinates : Set SpatialPoint)
    (field : SpatialVectorField M) (hmap : MapsTo chart.chart.symm coordinates region)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hfield : ContMDiffWithinAt (𝓡∂ 3) (𝓡∂ 3).tangent order
      (fun other => TotalSpace.mk' SpatialPoint other (field other)) region (chart.chart.symm point)) :
    ContDiffWithinAt ℝ order (chart.weightedDrift data field) coordinates point := by
  letI : ENat.LEInfty order := ⟨horder⟩
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  apply (contDiffWithinAt_piLp 2).mpr
  intro direction
  have hpair := hfield.inner_bundle
    (((chart.coordinateCovectorGradient_smoothAt data direction
      (chart.chart.map_target hpoint)).of_le horder).contMDiffWithinAt)
  have hcoordinate := chart.scalar_contDiffWithinAt_of_inverse_mapsTo horder region coordinates
    (fun other => data.metric.inner other (field other)
      (chart.coordinateCovectorGradient data direction other)) hpoint hmap hpair
  exact (((chart.volumeDensity_contDiffAt data hpoint).of_le horder).contDiffWithinAt).mul hcoordinate

end

end JSPPenrose.SmoothCoordinateChart
