module

public import JSPPenrose.CoordinateDecay
public import JSPPenrose.ContractionRegularity
public import JSPPenrose.InteriorEllipticChart

/-!
Smoothness of the actual tensor components in every interior chart.
These component maps provide the local profiles for finite-chart smoothing.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem tensorEntry_contDiffAt (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (row column : SpatialIndex) {coordinate : SpatialPoint} (hcoordinate : coordinate ∈ chart.chart.target) :
    ContDiffAt ℝ ∞ (fun other => chart.tensorInCoordinates data other row column) coordinate := by
  have hpoint := chart.chart.map_target hcoordinate
  have hentry := SmoothInitialData.tensorEvaluation_smoothAt data.tensor_smooth.contMDiffAt
    (chart.coordinateVector_smoothAt row hpoint) (chart.coordinateVector_smoothAt column hpoint)
  have hinverse := chart.inverse_smooth.contMDiffAt (chart.chart.open_target.mem_nhds hcoordinate)
  have hcomp := hentry.comp coordinate hinverse
  apply ContMDiffAt.contDiffAt
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [chart.chart.open_target.mem_nhds hcoordinate] with other hother
  change chart.tensorInCoordinates data other row column =
    data.secondFundamentalForm (chart.chart.symm other)
      (chart.coordinateVector row (chart.chart.symm other))
      (chart.coordinateVector column (chart.chart.symm other))
  rw [chart.coordinateVector_in_chart row hother, chart.coordinateVector_in_chart column hother]
  rfl

theorem tensorInCoordinates_contDiffAt (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {coordinate : SpatialPoint} (hcoordinate : coordinate ∈ chart.chart.target) :
    ContDiffAt ℝ ∞ (chart.tensorInCoordinates data) coordinate := by
  apply contDiffAt_pi.mpr
  intro row
  apply contDiffAt_pi.mpr
  intro column
  exact chart.tensorEntry_contDiffAt data row column hcoordinate

end

end JSPPenrose.SmoothCoordinateChart
