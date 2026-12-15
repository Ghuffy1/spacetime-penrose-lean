module

public import WeakPenrose.WeightedBochnerWeak
public import WeakPenrose.CoupledFiniteUpperHeight
public import WeakPenrose.CoupledProfileHeight
public import JSPPenrose.ScalarSourceH1

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open CoupledWarp Filter Manifold MeasureTheory Set
open scoped BigOperators ContDiff Manifold RealInnerProductSpace Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- The squared slope of the scalar in the initial-data metric. -/
def profileSlopeSquareInChart (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : SpatialPoint → ℝ) (point : SpatialPoint) : ℝ :=
  inner ℝ (gradient function point)
    (Elliptic.matrixCLM ((chart.metricInCoordinates data point)⁻¹) (gradient function point))

omit [T2Space M] in
theorem profileSlopeSquareInChart_nonneg
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : SpatialPoint → ℝ) {point : SpatialPoint} (hp : point ∈ chart.chart.target) :
    0 ≤ chart.profileSlopeSquareInChart data function point := by
  unfold profileSlopeSquareInChart Elliptic.matrixCLM
  rw [Matrix.inner_toEuclideanCLM]
  have hpositive := (chart.metricInCoordinates_posDef data hp).inv.posSemidef
  simpa only [star_trivial] using hpositive.dotProduct_mulVec_nonneg
    (WithLp.ofLp (gradient function point))

omit [T2Space M] in
theorem profileSlopeSquareInChart_contDiffAt
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {function : SpatialPoint → ℝ} {point : SpatialPoint} (hp : point ∈ chart.chart.target)
    (hfunction : ContDiffAt ℝ 2 function point) :
    ContDiffAt ℝ 1 (chart.profileSlopeSquareInChart data function) point := by
  have hmetric := chart.metricInCoordinates_contDiffAt data hp
  have hdet := (chart.metricInCoordinates_posDef data hp).det_pos.ne'
  have hinverse : ContDiffAt ℝ 1 (fun q => (chart.metricInCoordinates data q)⁻¹) point :=
    (contDiffAt_tensor_inverse hmetric hdet).of_le (by simp)
  have hgrad := coordinate_gradient_contDiffAt_one hfunction
  have hraised : ContDiffAt ℝ 1 (fun q =>
      Elliptic.matrixCLM ((chart.metricInCoordinates data q)⁻¹) (gradient function q)) point :=
    (RegularizedNorm.matrixOperatorMap.contDiff.contDiffAt.comp point hinverse).clm_apply hgrad
  exact hgrad.inner ℝ hraised

/-- The canonical profile height evaluated on the actual coordinate slope. -/
def profileHeightInChart (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hscale : 0 < scale) (value function : SpatialPoint → ℝ) (point : SpatialPoint) : ℝ :=
  profileHeight (V := ℝ) scale hscale
    (value point, Real.sqrt (chart.profileSlopeSquareInChart data function point))

omit [T2Space M] in
theorem profileHeightInChart_equation
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hscale : 0 < scale) (value function : SpatialPoint → ℝ)
    {point : SpatialPoint} (hp : point ∈ chart.chart.target) :
    heightResidual (profileLapse scale) (chart.profileSlopeSquareInChart data function point)
      (chart.profileHeightInChart data scale hscale value function point) = value point := by
  have heq := profileHeight_equation (V := ℝ) scale hscale
    (value point, Real.sqrt (chart.profileSlopeSquareInChart data function point))
  simpa only [profileHeightInChart, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (chart.profileSlopeSquareInChart_nonneg data function hp)] using heq

omit [T2Space M] in
theorem profileHeightInChart_contDiffOn
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hscale : 0 < scale)
    {region : Set SpatialPoint} (hregion : IsOpen region) (htarget : region ⊆ chart.chart.target)
    {value function : SpatialPoint → ℝ} (hvalue : ContDiffOn ℝ 1 value region)
    (hfunction : ContDiffOn ℝ 2 function region) :
    ContDiffOn ℝ 1 (chart.profileHeightInChart data scale hscale value function) region := by
  intro point hp
  exact contDiffWithinAt_one_height_of_normSquare_equation (profileLapse scale)
    (profileLapse_contDiff scale) (profileLapse_pos scale) (profileLapse_monotone hscale.le)
    (chart.profileHeightInChart data scale hscale value function) value
    (chart.profileSlopeSquareInChart data function) hp (hvalue point hp)
    ((chart.profileSlopeSquareInChart_contDiffAt data (htarget hp)
      (hfunction.contDiffAt (hregion.mem_nhds hp))).contDiffWithinAt)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun q hq =>
      chart.profileSlopeSquareInChart_nonneg data function (htarget hq))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun q hq =>
      chart.profileHeightInChart_equation data scale hscale value function (htarget hq))

/-- The coefficient e^{2t} l(t)^3 / X of the Bochner flux in the height equation. -/
def profileBochnerWeightInChart
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hscale : 0 < scale) (value function : SpatialPoint → ℝ)
    (point : SpatialPoint) : ℝ :=
  let height := chart.profileHeightInChart data scale hscale value function point
  let lapse := profileLapse scale height
  Real.exp (2 * height) * lapse ^ 3 /
    Real.sqrt (1 + lapse ^ 2 * chart.profileSlopeSquareInChart data function point)

omit [T2Space M] in
theorem profileBochnerWeightInChart_contDiffOn
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hscale : 0 < scale)
    {region : Set SpatialPoint} (hregion : IsOpen region) (htarget : region ⊆ chart.chart.target)
    {value function : SpatialPoint → ℝ} (hvalue : ContDiffOn ℝ 1 value region)
    (hfunction : ContDiffOn ℝ 2 function region) :
    ContDiffOn ℝ 1 (chart.profileBochnerWeightInChart data scale hscale value function) region := by
  let height := chart.profileHeightInChart data scale hscale value function
  let lapse := fun q => profileLapse scale (height q)
  have hheight := chart.profileHeightInChart_contDiffOn data scale hscale hregion htarget hvalue hfunction
  intro point hp
  have ht : ContDiffAt ℝ 1 height point := hheight.contDiffAt (hregion.mem_nhds hp)
  have hlapse : ContDiffAt ℝ 1 lapse point :=
    ((profileLapse_contDiff scale).of_le (by simp)).contDiffAt.comp point ht
  have hnorm := chart.profileSlopeSquareInChart_contDiffAt data (htarget hp)
    (hfunction.contDiffAt (hregion.mem_nhds hp))
  have hdenom : ContDiffAt ℝ 1
      (fun q => 1 + lapse q ^ 2 * chart.profileSlopeSquareInChart data function q) point :=
    contDiffAt_const.add ((hlapse.pow 2).mul hnorm)
  have hpositive : 0 < 1 + lapse point ^ 2 * chart.profileSlopeSquareInChart data function point :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg _) (chart.profileSlopeSquareInChart_nonneg data function (htarget hp))))
  have hexp : ContDiffAt ℝ 1 (fun q => Real.exp (2 * height q)) point :=
    Real.contDiff_exp.contDiffAt.comp point (contDiffAt_const.mul ht)
  exact (((hexp.mul (hlapse.pow 3)).div (hdenom.sqrt hpositive.ne')
    (Real.sqrt_pos.mpr hpositive).ne')).contDiffWithinAt

/-- The correction in the canonical height equation has an explicit weak
divergence at the finite regularity of the two profiles. -/
theorem integral_canonical_bochnerFlux_eq_neg_divergence
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (scale : ℝ) (hscale : 0 < scale)
    {region : Set SpatialPoint} (hregion : IsOpen region) (htarget : region ⊆ chart.chart.target)
    {value function test : SpatialPoint → ℝ}
    (hvalue : ContDiffOn ℝ 1 value region) (hfunction : ContDiffOn ℝ 2 function region)
    (htest : ContDiffOn ℝ 1 test region) (htestCompact : HasCompactSupport test)
    (htestInside : tsupport test ⊆ region) :
    let weight := chart.profileBochnerWeightInChart data scale hscale value function
    (∑ column, ∫ point in region, weight point * chart.bochnerFluxDensity data function column point *
      partialDerivative column test point) =
      ∫ point in region, -(weight point * chart.bochnerDivergenceDensity data function point +
        ∑ column, chart.bochnerFluxDensity data function column point *
          partialDerivative column weight point) * test point :=
  chart.integral_weighted_bochnerFlux_eq_neg_divergence data hinterior hregion htarget hfunction
    (chart.profileBochnerWeightInChart_contDiffOn data scale hscale hregion htarget hvalue hfunction)
    htest htestCompact htestInside

end

end JSPPenrose.SmoothCoordinateChart
