module

public import WeakPenrose.FiniteBochnerWeak

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff Manifold

local notation "Derivative" => SpatialPoint →L[ℝ] ℝ
local notation "SecondDerivative" => SpatialPoint →L[ℝ] Derivative

/-- The contravariant components of the Bochner flux
  B = (Hess f - (Δ f) g)(grad f, ·)♯. -/
def bochnerFluxComponent (metric : TensorField) (point : SpatialPoint)
    (first : Derivative) (second : SecondDerivative) (column : SpatialIndex) : ℝ :=
  let gradient := jetGradient metric point first
  let hessian := jetHessian metric point first second
  (∑ i, ∑ j, gradient i * hessian i j * (metric point)⁻¹ j column) -
    tensorTrace metric (fun _ => hessian) point * gradient column

/-- The distributional divergence |Hess f|² - (Δ f)² + Ric(grad f, grad f). -/
def bochnerDivergence (metric : TensorField) (point : SpatialPoint)
    (first : Derivative) (second : SecondDerivative) : ℝ :=
  let gradient := jetGradient metric point first
  let hessian := jetHessian metric point first second
  tensorNormSq metric (fun _ => hessian) point - tensorTrace metric (fun _ => hessian) point ^ 2 +
    ∑ i, ∑ j, gradient i * gradient j * coordinateRicci metric point i j

private theorem sum_bochnerFluxPairing
    (gradient derivative : SpatialIndex → ℝ) (hessian inverse : SpatialIndex → SpatialIndex → ℝ)
    (trace : ℝ) :
    (∑ k, ((∑ i, ∑ j, gradient i * hessian i j * inverse j k) - trace * gradient k) *
      derivative k) =
      (∑ i, ∑ j, gradient i * (∑ k, inverse j k * derivative k) * hessian i j) -
        trace * ∑ k, gradient k * derivative k := by
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun k _ => by ring

theorem bochnerJetIntegrand_eq_flux_source (metric : TensorField) (density : SpatialPoint → ℝ)
    (point : SpatialPoint) (first : Derivative) (second : SecondDerivative)
    (testValue : ℝ) (testDerivative : Derivative) :
    bochnerJetIntegrand metric density (point, first, second, testValue, testDerivative) =
      density point * ((∑ column, bochnerFluxComponent metric point first second column *
        testDerivative (spatialDirection column)) +
        testValue * bochnerDivergence metric point first second) := by
  unfold bochnerJetIntegrand bochnerFluxComponent bochnerDivergence
  dsimp only
  rw [sum_bochnerFluxPairing]
  rfl

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] in
private theorem continuousOn_bochnerJet_testCoefficients
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {region : Set SpatialPoint} (hregion : IsOpen region) (htarget : region ⊆ chart.chart.target)
    {function : SpatialPoint → ℝ} (hfunction : ContDiffOn ℝ 2 function region)
    (testValue : ℝ) (testDerivative : Derivative) :
    ContinuousOn (fun point => bochnerJetIntegrand (chart.metricInCoordinates data)
      (chart.volumeDensity data)
      (point, fderiv ℝ function point, fderiv ℝ (fderiv ℝ function) point,
        testValue, testDerivative)) region := by
  apply continuousOn_chartJetIntegrand chart data htarget
  intro point hp
  have hfirst : ContDiffAt ℝ 1 (fderiv ℝ function) point :=
    (hfunction.contDiffAt (hregion.mem_nhds hp)).fderiv_right (by norm_num)
  have hsecond : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ function)) point :=
    hfirst.fderiv_right (by norm_num)
  exact (hfirst.continuousAt.prodMk
    (hsecond.continuousAt.prodMk continuousAt_const)).continuousWithinAt

/-- The coordinate flux multiplied by Riemannian volume density. -/
def bochnerFluxDensity (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : SpatialPoint → ℝ) (column : SpatialIndex) (point : SpatialPoint) : ℝ :=
  chart.volumeDensity data point * bochnerFluxComponent (chart.metricInCoordinates data) point
    (fderiv ℝ function point) (fderiv ℝ (fderiv ℝ function) point) column

/-- The Bochner divergence multiplied by Riemannian volume density. -/
def bochnerDivergenceDensity (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : SpatialPoint → ℝ) (point : SpatialPoint) : ℝ :=
  chart.volumeDensity data point * bochnerDivergence (chart.metricInCoordinates data) point
    (fderiv ℝ function point) (fderiv ℝ (fderiv ℝ function) point)

omit [T2Space M] in
theorem bochnerFluxDensity_continuousOn
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {region : Set SpatialPoint} (hregion : IsOpen region) (htarget : region ⊆ chart.chart.target)
    {function : SpatialPoint → ℝ} (hfunction : ContDiffOn ℝ 2 function region)
    (column : SpatialIndex) :
    ContinuousOn (chart.bochnerFluxDensity data function column) region := by
  refine (continuousOn_bochnerJet_testCoefficients chart data hregion htarget hfunction
    0 (EuclideanSpace.proj column)).congr ?_
  intro point _
  dsimp only
  rw [bochnerJetIntegrand_eq_flux_source]
  simp [bochnerFluxDensity, spatialDirection, PiLp.single_apply, mul_ite]

omit [T2Space M] in
theorem bochnerDivergenceDensity_continuousOn
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {region : Set SpatialPoint} (hregion : IsOpen region) (htarget : region ⊆ chart.chart.target)
    {function : SpatialPoint → ℝ} (hfunction : ContDiffOn ℝ 2 function region) :
    ContinuousOn (chart.bochnerDivergenceDensity data function) region := by
  refine (continuousOn_bochnerJet_testCoefficients chart data hregion htarget hfunction 1 0).congr ?_
  intro point _
  dsimp only
  rw [bochnerJetIntegrand_eq_flux_source]
  simp [bochnerDivergenceDensity]

private theorem integrableOn_of_compact_test_pairing {region compact : Set SpatialPoint}
    {value : SpatialPoint → ℝ} (hregion : IsOpen region) (hcompact : IsCompact compact)
    (hinside : compact ⊆ region) (hvalue : ContinuousOn value region)
    (hzero : ∀ point ∉ compact, value point = 0) :
    IntegrableOn value region := by
  have hcompactIntegral : IntegrableOn value compact :=
    (hvalue.mono hinside).integrableOn_compact hcompact
  refine (integrableOn_congr_fun (f := compact.indicator value)
    (g := value) ?_ hregion.measurableSet).mp
      (((integrable_indicator_iff hcompact.measurableSet).mpr hcompactIntegral).integrableOn)
  intro point _
  by_cases hp : point ∈ compact
  · exact indicator_of_mem hp _
  · rw [indicator_of_notMem hp, hzero point hp]

private theorem weighted_pairing_algebra (density weight test source : ℝ)
    (flux dtest dweight : SpatialIndex → ℝ) :
    density * ((∑ k, flux k * (weight * dtest k + test * dweight k)) +
        (weight * test) * source) =
      (∑ k, weight * (density * flux k) * dtest k) +
        (weight * (density * source) + ∑ k, density * flux k * dweight k) * test := by
  have htest : (∑ k, density * (flux k * (weight * dtest k))) =
      ∑ k, weight * (density * flux k) * dtest k :=
    Finset.sum_congr rfl fun k _ => by ring
  have hweight : (∑ k, density * (flux k * (test * dweight k))) =
      ∑ k, (density * flux k * dweight k) * test :=
    Finset.sum_congr rfl fun k _ => by ring
  simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, htest, hweight]
  ring

/-- The test multiplied by the weight in the finite-regularity Bochner identity
gives the weighted weak flux equation, using Riemannian density on both sides. -/
theorem integral_weighted_bochnerFlux_eq_neg_divergence
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    {region : Set SpatialPoint} (hregion : IsOpen region) (htarget : region ⊆ chart.chart.target)
    {function weight test : SpatialPoint → ℝ}
    (hfunction : ContDiffOn ℝ 2 function region) (hweight : ContDiffOn ℝ 1 weight region)
    (htest : ContDiffOn ℝ 1 test region) (htestCompact : HasCompactSupport test)
    (htestInside : tsupport test ⊆ region) :
    (∑ column, ∫ point in region, weight point * chart.bochnerFluxDensity data function column point *
      partialDerivative column test point) =
      ∫ point in region, -(weight point * chart.bochnerDivergenceDensity data function point +
        ∑ column, chart.bochnerFluxDensity data function column point *
          partialDerivative column weight point) * test point := by
  let weightedTest := fun point => weight point * test point
  have hweightedTestInside : tsupport weightedTest ⊆ tsupport test :=
    tsupport_mul_subset_right (f := weight) (g := test)
  have hweak := chart.integral_bochnerJet_on_open_eq_zero data hinterior hregion htarget
    hfunction (hweight.mul htest)
    (htestCompact.of_isClosed_subset isClosed_closure hweightedTestInside)
    (hweightedTestInside.trans htestInside)
  let flux := chart.bochnerFluxDensity data function
  let divergence := chart.bochnerDivergenceDensity data function
  let fluxPairing := fun (column : SpatialIndex) point =>
    weight point * flux column point * partialDerivative column test point
  let sourcePairing := fun point =>
    (weight point * divergence point + ∑ column, flux column point *
      partialDerivative column weight point) * test point
  have hpartial {value : SpatialPoint → ℝ} (hvalue : ContDiffOn ℝ 1 value region)
      (column : SpatialIndex) : ContinuousOn (partialDerivative column value) region := by
    intro point hp
    exact ((((hvalue.contDiffAt (hregion.mem_nhds hp)).fderiv_right
      (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt).continuousWithinAt
  have hfluxCont := chart.bochnerFluxDensity_continuousOn data hregion htarget hfunction
  have hdivCont := chart.bochnerDivergenceDensity_continuousOn data hregion htarget hfunction
  have hfluxInt (column : SpatialIndex) : IntegrableOn (fluxPairing column) region := by
    refine integrableOn_of_compact_test_pairing hregion htestCompact htestInside
      ((hweight.continuousOn.mul (hfluxCont column)).mul (hpartial htest column)) ?_
    intro point hp
    simp [fluxPairing, partialDerivative, fderiv_of_notMem_tsupport ℝ hp]
  have hsourceInt : IntegrableOn sourcePairing region := by
    refine integrableOn_of_compact_test_pairing hregion htestCompact htestInside
      (((hweight.continuousOn.mul hdivCont).add
        (continuousOn_finsetSum _ fun column _ =>
          (hfluxCont column).mul (hpartial hweight column))).mul htest.continuousOn) ?_
    intro point hp
    simp [sourcePairing, image_eq_zero_of_notMem_tsupport hp]
  have hpairing (point : SpatialPoint) (hp : point ∈ region) :
      bochnerJetIntegrand (chart.metricInCoordinates data) (chart.volumeDensity data)
        (point, bochnerJet function weightedTest point) =
        (∑ column, fluxPairing column point) + sourcePairing point := by
    have hweightAt := (hweight.contDiffAt (hregion.mem_nhds hp)).differentiableAt (by norm_num)
    have htestAt := (htest.contDiffAt (hregion.mem_nhds hp)).differentiableAt (by norm_num)
    unfold bochnerJet weightedTest
    rw [bochnerJetIntegrand_eq_flux_source, fderiv_fun_mul hweightAt htestAt]
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact weighted_pairing_algebra (chart.volumeDensity data point) (weight point) (test point)
      (bochnerDivergence (chart.metricInCoordinates data) point (fderiv ℝ function point)
        (fderiv ℝ (fderiv ℝ function) point))
      (bochnerFluxComponent (chart.metricInCoordinates data) point (fderiv ℝ function point)
        (fderiv ℝ (fderiv ℝ function) point))
      (fun k => partialDerivative k test point) (fun k => partialDerivative k weight point)
  rw [setIntegral_congr_fun hregion.measurableSet hpairing,
    integral_add (integrable_finsetSum _ fun column _ => hfluxInt column) hsourceInt,
    integral_finsetSum _ (fun column _ => hfluxInt column)] at hweak
  have hfinish : (∑ column, ∫ point in region, fluxPairing column point) =
      -(∫ point in region, sourcePairing point) := by
    linarith only [hweak]
  simpa only [fluxPairing, sourcePairing, flux, divergence, neg_mul, integral_neg] using hfinish

end

end JSPPenrose.SmoothCoordinateChart
