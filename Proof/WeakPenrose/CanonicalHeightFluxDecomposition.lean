module

public import WeakPenrose.CanonicalHeightDerivative
public import WeakPenrose.CanonicalHeightFluxAlgebra

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open CoupledWarp Manifold Set
open scoped BigOperators ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- The density-weighted second profile flux has the required height
decomposition for a C2 potential and C1 prescribed value. -/
theorem canonical_height_flux_decomposition_in_chart
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hscale : 0 < scale)
    {region : Set SpatialPoint} (hregion : IsOpen region) (htarget : region ⊆ chart.chart.target)
    {value function : SpatialPoint → ℝ} (hvalue : ContDiffOn ℝ 1 value region)
    (hfunction : ContDiffOn ℝ 2 function region)
    {point : SpatialPoint} (hp : point ∈ region)
    (drift : SpatialIndex → ℝ) (driftFactor : ℝ) (column : SpatialIndex) :
    let metric := chart.metricInCoordinates data
    let height := chart.profileHeightInChart data scale hscale value function
    let time := height point
    let lapse := profileLapse scale time
    let normSq := chart.profileSlopeSquareInChart data function point
    let denominator := 1 + lapse ^ 2 * normSq
    let xFactor := Real.sqrt denominator
    let response := normSquareResponse (profileLapse scale) time normSq
    let slopeSquared := lapse ^ 2 / denominator
    let projection := (profileSlope scale time + 4) / response * slopeSquared
    let density := chart.volumeDensity data point
    let conformal := Real.exp (2 * time) * lapse * xFactor
    let weight := chart.profileBochnerWeightInChart data scale hscale value function point
    let grad := jetGradient metric point (fderiv ℝ function point)
    let hessian := jetHessian metric point (fderiv ℝ function point) (fderiv ℝ (fderiv ℝ function) point)
    let axial := fun i j => (metric point)⁻¹ i j - projection * grad i * grad j
    let firstTrace := tensorTrace metric (fun _ => hessian) point -
      projection * ∑ i, ∑ j, grad i * grad j * hessian i j
    density * conformal * (∑ i, axial i column *
      (4 * partialDerivative i value point + driftFactor * drift i)) =
      (∑ i, density * conformal * response * axial i column * partialDerivative i height point) +
        (weight * chart.bochnerFluxDensity data function column point +
          (density * weight * firstTrace * grad column +
            density * conformal * driftFactor * ∑ i, axial i column * drift i)) := by
  dsimp only
  let metric := chart.metricInCoordinates data
  let height := chart.profileHeightInChart data scale hscale value function
  let time := height point
  let lapse := profileLapse scale time
  let normSq := chart.profileSlopeSquareInChart data function point
  let denominator := 1 + lapse ^ 2 * normSq
  let xFactor := Real.sqrt denominator
  let response := normSquareResponse (profileLapse scale) time normSq
  let slopeSquared := lapse ^ 2 / denominator
  let projection := (profileSlope scale time + 4) / response * slopeSquared
  let density := chart.volumeDensity data point
  let conformal := Real.exp (2 * time) * lapse * xFactor
  let weight := chart.profileBochnerWeightInChart data scale hscale value function point
  let grad := jetGradient metric point (fderiv ℝ function point)
  let hessian := jetHessian metric point (fderiv ℝ function point) (fderiv ℝ (fderiv ℝ function) point)
  let ordinaryTrace := tensorTrace metric (fun _ => hessian) point
  have hdenominator : 0 < denominator := by
    have hn : 0 ≤ normSq := chart.profileSlopeSquareInChart_nonneg data function (htarget hp)
    dsimp only [denominator]
    positivity
  have hx : 0 < xFactor := Real.sqrt_pos.mpr hdenominator
  have hsquare : xFactor ^ 2 = denominator := Real.sq_sqrt hdenominator.le
  have hweight : conformal * slopeSquared = weight := by
    change Real.exp (2 * time) * lapse * xFactor * (lapse ^ 2 / denominator) =
      Real.exp (2 * time) * lapse ^ 3 / xFactor
    rw [← hsquare]
    field_simp [hx.ne']
  have hessianSymmetric (i j : SpatialIndex) : hessian i j = hessian j i := by
    have hfun := hfunction.contDiffAt (hregion.mem_nhds hp)
    have hsecond := (hfun.isSymmSndFDerivAt (by norm_num)).eq
      (spatialDirection i) (spatialDirection j)
    simp only [hessian, jetHessian, hsecond, metric,
      chart.coordinateChristoffel_symmetric data point _ i j]
  have hderivative (i : SpatialIndex) :
      4 * partialDerivative i value point = response * partialDerivative i height point +
        slopeSquared * ∑ j, grad j * hessian i j :=
    chart.canonical_height_derivative_identity data scale hscale hregion htarget hvalue hfunction hp i
  let inverse : CovariantTensor := (metric point)⁻¹
  have hsplit := ClosedFloorEstimates.axial_height_flux_decomposition_in_coordinates
    (fun i j => inverse i j) hessian grad (fun i => partialDerivative i value point)
    (fun i => partialDerivative i height point) drift density conformal response projection
    slopeSquared driftFactor ordinaryTrace hessianSymmetric hderivative column
  dsimp only at hsplit
  rw [hweight] at hsplit
  let bochner := (∑ i, ∑ j, grad i * hessian i j * inverse j column) - ordinaryTrace * grad column
  let axial := fun i j => inverse i j - projection * grad i * grad j
  let firstTrace := ordinaryTrace - projection * ∑ i, ∑ j, grad i * grad j * hessian i j
  change _ = (∑ i, density * conformal * response * axial i column * partialDerivative i height point) +
    (density * weight * bochner + (density * weight * firstTrace * grad column +
      density * conformal * driftFactor * ∑ i, axial i column * drift i)) at hsplit
  have hdensity : density * weight * bochner = weight * (density * bochner) := by ring
  rw [hdensity] at hsplit
  exact hsplit

end

end JSPPenrose.SmoothCoordinateChart
