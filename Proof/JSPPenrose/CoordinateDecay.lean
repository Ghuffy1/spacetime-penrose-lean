module

public import JSPPenrose.ComponentwiseDecay
public import JSPPenrose.CoordinateVolumeDensity

/-!
The smooth asymptotic metric and tensor satisfy the ordinary componentwise
coordinate-decay conditions exactly when they satisfy the project's
differentiated tensor-norm conditions.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem metricInCoordinates_contDiffAt (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    ContDiffAt ℝ ∞ (endChart.metricInCoordinates data) x := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  exact endChart.metricEntry_contDiffAt data i j hx

theorem tensorEntry_contDiffAt (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (i j : SpatialIndex) {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    ContDiffAt ℝ ∞ (fun z => endChart.tensorInCoordinates data z i j) x := by
  have hy := endChart.chart.map_target hx
  have hentry := SmoothInitialData.tensorEvaluation_smoothAt data.tensor_smooth.contMDiffAt
    (endChart.coordinateVector_smoothAt i hy) (endChart.coordinateVector_smoothAt j hy)
  have hinverse := endChart.inverse_smooth.contMDiffAt (endChart.chart.open_target.mem_nhds hx)
  have hcomp := hentry.comp x hinverse
  apply ContMDiffAt.contDiffAt
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [endChart.chart.open_target.mem_nhds hx] with z hz
  change endChart.tensorInCoordinates data z i j =
    data.secondFundamentalForm (endChart.chart.symm z)
      (endChart.coordinateVector i (endChart.chart.symm z))
      (endChart.coordinateVector j (endChart.chart.symm z))
  rw [endChart.coordinateVector_in_chart i hz, endChart.coordinateVector_in_chart j hz]
  rfl

theorem tensorInCoordinates_contDiffAt (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    ContDiffAt ℝ ∞ (endChart.tensorInCoordinates data) x := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  exact endChart.tensorEntry_contDiffAt data i j hx

/-- The ordinary componentwise `O₂` and `O₁` conditions in the asymptotic coordinates. -/
def HasRequiredCoordinateDecay (endChart : AsymptoticEnd M) (data : SmoothInitialData M) : Prop :=
  ∃ rate > (1 / 2 : ℝ),
    CoordinatePartialTensorDecay 2 rate (fun x => endChart.metricInCoordinates data x - 1) ∧
    CoordinatePartialTensorDecay 1 (rate + 1) (endChart.tensorInCoordinates data)

/-- The formal asymptotic-decay predicate agrees with ordinary coordinate partial derivatives. -/
theorem hasRequiredDecay_iff_coordinatePartial (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) :
    endChart.HasRequiredDecay data ↔ endChart.HasRequiredCoordinateDecay data := by
  have hmetric (rate : ℝ) :
      TensorDecay 2 rate (fun x => endChart.metricInCoordinates data x - 1) ↔
        CoordinatePartialTensorDecay 2 rate (fun x => endChart.metricInCoordinates data x - 1) := by
    apply tensorDecay_iff_coordinatePartial (by rfl) rate _ endChart.radius
    intro x hx
    have hx' : x ∈ endChart.chart.target := by
      simpa only [endChart.chart_target, Set.mem_ofPred_eq] using hx
    exact ((endChart.metricInCoordinates_contDiffAt data hx').sub contDiffAt_const).of_le (by simp)
  have htensor (rate : ℝ) :
      TensorDecay 1 (rate + 1) (endChart.tensorInCoordinates data) ↔
        CoordinatePartialTensorDecay 1 (rate + 1) (endChart.tensorInCoordinates data) := by
    apply tensorDecay_iff_coordinatePartial (by norm_num) (rate + 1) _ endChart.radius
    intro x hx
    have hx' : x ∈ endChart.chart.target := by
      simpa only [endChart.chart_target, Set.mem_ofPred_eq] using hx
    exact (endChart.tensorInCoordinates_contDiffAt data hx').of_le (by simp)
  unfold HasRequiredDecay HasRequiredCoordinateDecay
  apply exists_congr
  intro rate
  rw [hmetric rate, htensor rate]

end

end JSPPenrose.AsymptoticEnd
