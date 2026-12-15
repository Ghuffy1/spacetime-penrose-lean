module

public import WeakPenrose.CanonicalHeightDerivative

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open CoupledWarp Manifold Set
open scoped BigOperators ContDiff Manifold

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- At a critical height the derivative of the Bochner weight comes entirely
from variation of the squared metric slope. -/
theorem partialDerivative_profileBochnerWeight_at_critical
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hscale : 0 < scale)
    {region : Set SpatialPoint} (hregion : IsOpen region) (htarget : region ⊆ chart.chart.target)
    {value function : SpatialPoint → ℝ} (hvalue : ContDiffOn ℝ 1 value region)
    (hfunction : ContDiffOn ℝ 2 function region)
    {point : SpatialPoint} (hp : point ∈ region)
    (hcritical : fderiv ℝ (chart.profileHeightInChart data scale hscale value function) point = 0)
    (column : SpatialIndex) :
    let height := chart.profileHeightInChart data scale hscale value function
    let lapse := profileLapse scale (height point)
    let normSq := chart.profileSlopeSquareInChart data function
    let denominator := 1 + lapse ^ 2 * normSq point
    let weight := chart.profileBochnerWeightInChart data scale hscale value function
    partialDerivative column weight point =
      -weight point * (lapse ^ 2 / (2 * denominator)) * partialDerivative column normSq point := by
  dsimp only
  let height := chart.profileHeightInChart data scale hscale value function
  let lapse := fun q => profileLapse scale (height q)
  let normSq := chart.profileSlopeSquareInChart data function
  let denominator := fun q => 1 + lapse q ^ 2 * normSq q
  let numerator := fun q => Real.exp (2 * height q) * lapse q ^ 3
  let weight := chart.profileBochnerWeightInChart data scale hscale value function
  have hnormPos : 0 ≤ normSq point := chart.profileSlopeSquareInChart_nonneg data function (htarget hp)
  have hdenomPos : 0 < denominator point := by
    dsimp only [denominator]
    positivity
  have hxPos : 0 < Real.sqrt (denominator point) := Real.sqrt_pos.mpr hdenomPos
  have hheightDiff := ((chart.profileHeightInChart_contDiffOn data scale hscale hregion
    htarget hvalue hfunction).contDiffAt (hregion.mem_nhds hp)).differentiableAt (by norm_num)
  have ht : HasFDerivAt height (0 : SpatialPoint →L[ℝ] ℝ) point := by
    simpa only [height, hcritical] using hheightDiff.hasFDerivAt
  have hl : HasFDerivAt lapse (0 : SpatialPoint →L[ℝ] ℝ) point := by
    simpa only [lapse, Function.comp_def, smul_zero] using
      (profileLapse_hasDerivAt scale (height point)).comp_hasFDerivAt point ht
  have htimes : HasFDerivAt (fun q => 2 * height q) (0 : SpatialPoint →L[ℝ] ℝ) point := by
    simpa only [smul_zero] using ht.const_mul (2 : ℝ)
  have hexp : HasFDerivAt (fun q => Real.exp (2 * height q)) (0 : SpatialPoint →L[ℝ] ℝ) point := by
    simpa only [Function.comp_def, smul_zero] using
      (Real.hasDerivAt_exp (2 * height point)).comp_hasFDerivAt point htimes
  have hnumerator : HasFDerivAt numerator (0 : SpatialPoint →L[ℝ] ℝ) point := by
    have h := hexp.mul (hl.pow 3)
    change HasFDerivAt numerator _ point at h
    simpa only [smul_zero, add_zero] using h
  have hnormDiff := (chart.profileSlopeSquareInChart_contDiffAt data (htarget hp)
    (hfunction.contDiffAt (hregion.mem_nhds hp))).differentiableAt (by norm_num)
  have hdenominator : HasFDerivAt denominator
      (lapse point ^ 2 • fderiv ℝ normSq point) point := by
    have h := ((hl.pow 2).mul hnormDiff.hasFDerivAt).const_add (1 : ℝ)
    change HasFDerivAt denominator _ point at h
    simpa only [smul_zero, add_zero] using h
  have hcomputed := hnumerator.mul
    ((hasDerivAt_inv hxPos.ne').comp_hasFDerivAt point (hdenominator.sqrt hdenomPos.ne'))
  have hfunctionEq : (fun q => numerator q * (Real.sqrt (denominator q))⁻¹) = weight := by
    funext q
    simp only [weight, profileBochnerWeightInChart, numerator, denominator, lapse, height, normSq,
      div_eq_mul_inv]
  change HasFDerivAt (fun q => numerator q * (Real.sqrt (denominator q))⁻¹) _ point at hcomputed
  rw [hfunctionEq] at hcomputed
  change partialDerivative column weight point =
    -weight point * (lapse point ^ 2 / (2 * denominator point)) *
      partialDerivative column normSq point
  unfold partialDerivative
  rw [hcomputed.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, zero_apply, mul_zero, add_zero,
    Real.sq_sqrt hdenomPos.le]
  change numerator point * (-(denominator point)⁻¹ *
    ((1 / (2 * Real.sqrt (denominator point))) *
      (lapse point ^ 2 * fderiv ℝ normSq point (spatialDirection column)))) =
      -(numerator point / Real.sqrt (denominator point)) *
        (lapse point ^ 2 / (2 * denominator point)) *
          fderiv ℝ normSq point (spatialDirection column)
  field_simp [hdenomPos.ne', hxPos.ne']

/-- The weak weighted Bochner divergence at an interior critical height
is an explicit algebraic expression in the first and second jets. -/
theorem canonical_bochner_divergence_at_critical
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hscale : 0 < scale)
    {region : Set SpatialPoint} (hregion : IsOpen region) (htarget : region ⊆ chart.chart.target)
    {value function : SpatialPoint → ℝ} (hvalue : ContDiffOn ℝ 1 value region)
    (hfunction : ContDiffOn ℝ 2 function region)
    {point : SpatialPoint} (hp : point ∈ region)
    (hcritical : fderiv ℝ (chart.profileHeightInChart data scale hscale value function) point = 0) :
    let height := chart.profileHeightInChart data scale hscale value function
    let lapse := profileLapse scale (height point)
    let normSq := chart.profileSlopeSquareInChart data function
    let denominator := 1 + lapse ^ 2 * normSq point
    let weight := chart.profileBochnerWeightInChart data scale hscale value function
    let flux := chart.bochnerFluxDensity data function
    let divergence := chart.bochnerDivergenceDensity data function
    let metric := chart.metricInCoordinates data
    let grad := jetGradient metric point (fderiv ℝ function point)
    let hessian := jetHessian metric point (fderiv ℝ function point) (fderiv ℝ (fderiv ℝ function) point)
    weight point * divergence point +
      (∑ column, flux column point * partialDerivative column weight point) =
        weight point * (divergence point -
          (lapse ^ 2 / denominator) * ∑ column, flux column point * ∑ i, grad i * hessian column i) := by
  dsimp only
  let height := chart.profileHeightInChart data scale hscale value function
  let lapse := profileLapse scale (height point)
  let normSq := chart.profileSlopeSquareInChart data function
  let denominator := 1 + lapse ^ 2 * normSq point
  let weight := chart.profileBochnerWeightInChart data scale hscale value function
  let flux := chart.bochnerFluxDensity data function
  let divergence := chart.bochnerDivergenceDensity data function
  let metric := chart.metricInCoordinates data
  let grad := jetGradient metric point (fderiv ℝ function point)
  let hessian := jetHessian metric point (fderiv ℝ function point) (fderiv ℝ (fderiv ℝ function) point)
  let action := fun column => ∑ i, grad i * hessian column i
  have hderivative (column : SpatialIndex) :
      partialDerivative column weight point =
        -weight point * (lapse ^ 2 / denominator) * action column := by
    have h := chart.partialDerivative_profileBochnerWeight_at_critical data scale hscale hregion htarget
      hvalue hfunction hp hcritical column
    change _ = -weight point * (lapse ^ 2 / (2 * denominator)) *
      partialDerivative column normSq point at h
    have hsquare := chart.partialDerivative_profileSlopeSquareInChart data hregion htarget hfunction hp column
    change partialDerivative column normSq point = 2 * action column at hsquare
    rw [h, hsquare]
    ring
  have hsum :
      (∑ column, flux column point * partialDerivative column weight point) =
        -weight point * (lapse ^ 2 / denominator) * ∑ column, flux column point * action column := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun column _ => by rw [hderivative]; ring
  change weight point * divergence point +
    (∑ column, flux column point * partialDerivative column weight point) =
      weight point * (divergence point -
        (lapse ^ 2 / denominator) * ∑ column, flux column point * action column)
  rw [hsum]
  ring

end

end JSPPenrose.SmoothCoordinateChart
