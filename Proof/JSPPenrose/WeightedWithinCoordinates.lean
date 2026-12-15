import JSPPenrose.FrozenWithinPrincipal
import JSPPenrose.WeightedInteriorCoefficients

/-! Finite within regularity passes to the actual weighted matrix and source in smooth coordinates. -/



set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section
set_option maxHeartbeats 1400000

open Bundle Filter Manifold Matrix Metric Set
open scoped BigOperators ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem scalar_contDiffWithinAt_of_inverse_mapsTo
    (chart : SmoothCoordinateChart M) {order : ℕ∞ω} (horder : order ≤ ∞)
    (region : Set M) (coordinates : Set SpatialPoint) (function : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hmap : MapsTo chart.chart.symm coordinates region)
    (hfunction : ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ) order function region (chart.chart.symm point)) :
    ContDiffWithinAt ℝ order (function ∘ chart.chart.symm) coordinates point := by
  have hinverse := (chart.inverse_smooth.contMDiffAt
    (chart.chart.open_target.mem_nhds hpoint)).of_le horder
  exact (hfunction.comp point hinverse.contMDiffWithinAt hmap).contDiffWithinAt

theorem weightedPrincipal_contDiffWithinAt_of_inverse_mapsTo
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {order : ℕ∞ω} (horder : order ≤ ∞)
    (region : Set M) (coordinates : Set SpatialPoint)
    (tensor : IntrinsicTensorField M) (weight : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hmap : MapsTo chart.chart.symm coordinates region)
    (htensor : ContMDiffWithinAt (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) order
      (fun other => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) other (tensor other))
      region (chart.chart.symm point))
    (hweight : ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ) order weight region (chart.chart.symm point)) :
    ContDiffWithinAt ℝ order (chart.weightedPrincipal data tensor weight) coordinates point := by
  letI : ENat.LEInfty order := ⟨horder⟩
  have hsource := chart.chart.map_target hpoint
  have hweightCoordinate := chart.scalar_contDiffWithinAt_of_inverse_mapsTo horder
    region coordinates weight hpoint hmap hweight
  apply contDiffWithinAt_pi.mpr
  intro row
  apply contDiffWithinAt_pi.mpr
  intro column
  have hentry := IntrinsicFixedProfileWithin.tensorEvaluation_contMDiffWithinAt_order horder htensor
    (((chart.coordinateCovectorGradient_smoothAt data row hsource).of_le horder).contMDiffWithinAt)
    (((chart.coordinateCovectorGradient_smoothAt data column hsource).of_le horder).contMDiffWithinAt)
  have hentryCoordinate := chart.scalar_contDiffWithinAt_of_inverse_mapsTo horder region coordinates
    (fun other => tensor other (chart.coordinateCovectorGradient data row other)
      (chart.coordinateCovectorGradient data column other)) hpoint hmap hentry
  exact (((chart.volumeDensity_contDiffAt data hpoint).of_le horder).contDiffWithinAt.mul
    (contDiffWithinAt_const.mul hweightCoordinate)).mul hentryCoordinate

theorem weightedSource_contDiffWithinAt_of_inverse_mapsTo
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {order : ℕ∞ω} (horder : order ≤ ∞)
    (region : Set M) (coordinates : Set SpatialPoint) (source : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hmap : MapsTo chart.chart.symm coordinates region)
    (hsource : ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ) order source region (chart.chart.symm point)) :
    ContDiffWithinAt ℝ order (chart.weightedSource data source) coordinates point :=
  (((chart.volumeDensity_contDiffAt data hpoint).of_le horder).contDiffWithinAt).mul
    (chart.scalar_contDiffWithinAt_of_inverse_mapsTo horder region coordinates source hpoint hmap hsource)

end
end JSPPenrose.SmoothCoordinateChart
