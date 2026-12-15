module

public import JSPPenrose.RegularizedComparison
public import JSPPenrose.EndCompactification
public import JSPPenrose.CoordinateTruncationGeometry

/-!
A positive exterior subbarrier has positive metric Laplacian and an
inverse-radius lower bound. Comparison with a positive superharmonic
scalar gives a quantitative lower bound for that same scalar.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold

private theorem euclideanLaplacian_const_mul_at
    {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hfunction : ContDiffAt ℝ 2 function point) (scalar : ℝ) :
    euclideanLaplacian (fun other => scalar * function other) point =
      scalar * euclideanLaplacian function point := by
  rw [euclideanLaplacian_eq_iteratedFDeriv (contDiffAt_const.mul hfunction),
    euclideanLaplacian_eq_iteratedFDeriv hfunction]
  have hderivative := iteratedFDeriv_const_smul_apply' (a := scalar) hfunction
  change iteratedFDeriv ℝ 2 (fun other => scalar * function other) point =
    scalar • iteratedFDeriv ℝ 2 function point at hderivative
  rw [hderivative]
  simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]

def exteriorRadialSubbarrier (exponent : ℝ) (point : SpatialPoint) : ℝ :=
  euclideanDecayWeight 1 point - (1 / 2 : ℝ) * exteriorRadialBarrier exponent point

theorem exteriorRadialSubbarrier_contDiff (exponent : ℝ) :
    ContDiff ℝ ∞ (exteriorRadialSubbarrier exponent) :=
  (euclideanDecayWeight_contDiff 1).sub
    (contDiff_const.mul (exteriorRadialBarrier_contDiff exponent))

theorem exteriorRadialSubbarrier_bounds (exponent : ℝ) (hexponent : 0 ≤ exponent)
    (point : SpatialPoint) :
    0 < exteriorRadialSubbarrier exponent point ∧
      exteriorRadialSubbarrier exponent point ≤ 1 ∧
      (1 / 2 : ℝ) * euclideanDecayWeight 1 point ≤ exteriorRadialSubbarrier exponent point := by
  have hfirst := euclideanDecayWeight_pos 1 point
  have hsecond := euclideanDecayWeight_pos (1 + exponent) point
  have hfirstBound := euclideanDecayWeight_le_one 1 (by norm_num) point
  have hsecondBound := euclideanDecayWeight_le_one (1 + exponent) (by linarith) point
  dsimp only [exteriorRadialSubbarrier, exteriorRadialBarrier]
  constructor
  · linarith
  constructor <;> linarith

theorem exteriorRadialSubbarrier_derivativeDecay (exponent : ℝ) (hexponent : 0 ≤ exponent) :
    DerivativeDecay 2 1 (exteriorRadialSubbarrier exponent) := by
  have hfirst := euclideanDecayWeight_derivativeDecay 1 (by norm_num)
  have hsecond := (exteriorRadialBarrier_derivativeDecay exponent hexponent).const_smul
    (-1 / 2) 0 (fun point _ => (exteriorRadialBarrier_contDiff exponent).contDiffAt.of_le (by simp))
  have hsum := hfirst.add hsecond 0
    (fun point _ => (euclideanDecayWeight_contDiff 1).contDiffAt.of_le (by simp))
    (fun point _ => ((exteriorRadialBarrier_contDiff exponent).const_smul (-1 / 2)).contDiffAt.of_le
      (by simp))
  have hequal : (euclideanDecayWeight 1 +
      fun point => (-1 / 2 : ℝ) • exteriorRadialBarrier exponent point) =
      exteriorRadialSubbarrier exponent := by
    funext point
    change euclideanDecayWeight 1 point + (-1 / 2 : ℝ) * exteriorRadialBarrier exponent point = _
    dsimp only [exteriorRadialSubbarrier]
    ring
  rw [hequal] at hsum
  exact hsum

theorem exteriorRadialSubbarrier_laplacian_bound (exponent : ℝ)
    (hexponent : 0 < exponent) (hsmall : exponent < 1) :
    ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ),
      ∀ point : SpatialPoint, radius < ‖point‖ →
        constant * ‖point‖ ^ (-(3 + exponent)) ≤
          euclideanLaplacian (exteriorRadialSubbarrier exponent) point := by
  obtain ⟨constant, hconstant, barrierRadius, hbarrierRadius, hbarrier⟩ :=
    exteriorRadialBarrier_laplacian_bound exponent hexponent
  have hbaseDecay := ((euclideanDecayWeight_derivativeDecay 5 (by norm_num)).mono_order
    (by norm_num : 0 ≤ 2)).const_smul 3 0
    (fun point _ => (euclideanDecayWeight_contDiff 5).contDiffAt.of_le (by norm_num))
  obtain ⟨baseRadius, _hbaseRadius, hbase⟩ := hbaseDecay.eventually_norm_le_rpow
    (show 3 + exponent < 5 by linarith) (constant / 4) (by positivity)
  let radius := max barrierRadius baseRadius
  refine ⟨constant / 4, by positivity, radius,
    hbarrierRadius.trans_le (le_max_left _ _), ?_⟩
  intro point hpoint
  have hfirst : ContDiffAt ℝ 2 (euclideanDecayWeight 1) point :=
    (euclideanDecayWeight_contDiff 1).contDiffAt.of_le (by simp)
  have hsecond : ContDiffAt ℝ 2 (exteriorRadialBarrier exponent) point :=
    (exteriorRadialBarrier_contDiff exponent).contDiffAt.of_le (by simp)
  have hbaseBound : 3 * euclideanDecayWeight 5 point ≤
      (constant / 4) * ‖point‖ ^ (-(3 + exponent)) := by
    simpa only [smul_eq_mul, Real.norm_of_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (euclideanDecayWeight_pos 5 point).le)] using
      hbase point ((le_max_right _ _).trans_lt hpoint)
  have hbarrierBound := hbarrier point ((le_max_left _ _).trans_lt hpoint)
  change constant / 4 * ‖point‖ ^ (-(3 + exponent)) ≤
    euclideanLaplacian (fun other => euclideanDecayWeight 1 other -
      (1 / 2 : ℝ) * exteriorRadialBarrier exponent other) point
  rw [euclideanLaplacian_sub hfirst (contDiffAt_const.mul hsecond),
    euclideanLaplacian_const_mul_at hsecond, euclideanDecayWeight_laplacian_one]
  nlinarith

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_exterior_radial_laplacian_subbarrier
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) :
    ∃ exponent > (0 : ℝ), exponent < 1 ∧
      ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
        ∀ point : SpatialPoint, radius < ‖point‖ →
          constant * ‖point‖ ^ (-(3 + exponent)) ≤
            coordinateLaplacian (endChart.metricInCoordinates data)
              (exteriorRadialSubbarrier exponent) point := by
  obtain ⟨metricRate, hmetricRate, hcomparison⟩ :=
    endChart.exists_laplacian_comparison_rate data hdecay
  let exponent := min (metricRate / 2) (1 / 2)
  have hexponent : 0 < exponent := lt_min (by linarith) (by norm_num)
  have hsmallMetric : exponent < metricRate := (min_le_left _ _).trans_lt (by linarith)
  have hsmallOne : exponent < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨constant, hconstant, flatRadius, hflatRadius, hflat⟩ :=
    exteriorRadialSubbarrier_laplacian_bound exponent hexponent hsmallOne
  have herror := hcomparison (exteriorRadialSubbarrier exponent) 1
    (fun point _ => (exteriorRadialSubbarrier_contDiff exponent).contDiffAt.of_le (by simp))
    (exteriorRadialSubbarrier_derivativeDecay exponent hexponent.le)
  obtain ⟨errorRadius, _herrorRadius, herrorBound⟩ := herror.eventually_norm_le_rpow
    (show 3 + exponent < metricRate + 1 + 2 by linarith) (constant / 2) (by positivity)
  let radius := max endChart.radius (max flatRadius errorRadius)
  refine ⟨exponent, hexponent, hsmallOne, constant / 2, by positivity, radius,
    endChart.radius_pos.trans_le (le_max_left _ _), le_max_left _ _, ?_⟩
  intro point hpoint
  have hflatPoint := hflat point (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hpoint)
  have herrorPoint := herrorBound point (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hpoint)
  rw [Real.norm_eq_abs] at herrorPoint
  have hlower := (abs_le.mp herrorPoint).1
  nlinarith

theorem exists_smooth_exterior_laplacian_subbarrier [T2Space M]
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) :
    ∃ barrier : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ barrier ∧
      (∀ point, 0 < barrier point ∧ barrier point ≤ 1) ∧
      DerivativeDecay 2 1 (barrier ∘ endChart.chart.symm) ∧
      ∃ lowerConstant > (0 : ℝ), ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
        ∀ point : SpatialPoint, radius < ‖point‖ →
          lowerConstant * ‖point‖ ^ (-1 : ℝ) ≤ barrier (endChart.chart.symm point) ∧
            0 < data.laplacian barrier (endChart.chart.symm point) := by
  obtain ⟨exponent, hexponent, _hsmall, constant, hconstant, flatRadius, hflatRadius,
      hflatEnd, hflat⟩ := endChart.exists_exterior_radial_laplacian_subbarrier data hdecay
  obtain ⟨barrier, hbarrier, hvalues, tailRadius, _htailRadius, _htailEnd, htail⟩ :=
    endChart.exists_smooth_positive_radial_extension data hdecay
      (exteriorRadialSubbarrier exponent) (exteriorRadialSubbarrier_contDiff exponent)
      (fun point _ => ⟨(exteriorRadialSubbarrier_bounds exponent hexponent.le point).1,
        (exteriorRadialSubbarrier_bounds exponent hexponent.le point).2.1⟩)
  have hbarrierDecay : DerivativeDecay 2 1 (barrier ∘ endChart.chart.symm) :=
    (exteriorRadialSubbarrier_derivativeDecay exponent hexponent.le).congr_tail tailRadius
      (fun point hpoint => (htail point hpoint).symm)
  let lowerConstant := (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hlowerConstant : 0 < lowerConstant := by dsimp only [lowerConstant]; positivity
  let radius := max 1 (max flatRadius tailRadius)
  have hflatLe : flatRadius ≤ radius := (le_max_left _ _).trans (le_max_right _ _)
  have htailLe : tailRadius ≤ radius := (le_max_right _ _).trans (le_max_right _ _)
  have hendLe : endChart.radius ≤ radius := hflatEnd.trans hflatLe
  refine ⟨barrier, hbarrier, hvalues, hbarrierDecay, lowerConstant, hlowerConstant,
    radius, zero_lt_one.trans_le (le_max_left _ _), hendLe, ?_⟩
  intro point hpoint
  have hflatPoint := hflatLe.trans_lt hpoint
  have htailPoint := htailLe.trans_lt hpoint
  have htarget : point ∈ endChart.chart.target := by
    rw [endChart.chart_target]
    exact hendLe.trans_lt hpoint
  constructor
  · rw [htail point htailPoint]
    have hweight := euclideanDecayWeight_lower_bound 1 (by norm_num) point
      ((le_max_left _ _).trans hpoint.le)
    have hbound := (exteriorRadialSubbarrier_bounds exponent hexponent.le point).2.2
    dsimp only [lowerConstant]
    nlinarith
  · have hequal : (barrier ∘ endChart.chart.symm) =ᶠ[𝓝 point] exteriorRadialSubbarrier exponent := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds htailPoint] with other hother
      exact htail other hother
    rw [endChart.laplacian_eq_coordinates data barrier hbarrier htarget,
      coordinateLaplacian_congr_of_eventuallyEq _ hequal]
    exact (mul_pos hconstant (Real.rpow_pos_of_pos (endChart.radius_pos.trans
      (hendLe.trans_lt hpoint)) _)).trans_le (hflat point hflatPoint)

theorem exists_inverse_radius_lower_bound_of_positive_superharmonic [T2Space M] [ConnectedSpace M]
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (hcoreNonempty : endChart.compactSet.Nonempty)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hpositive : ∀ point, 0 < function point)
    (hlimit : Tendsto function (cocompact M) (𝓝 0))
    (hlaplacian : ∀ point, (𝓡∂ 3).IsInteriorPoint point → data.laplacian function point < 0) :
    ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
      ∀ point : SpatialPoint, radius < ‖point‖ →
        constant * ‖point‖ ^ (-1 : ℝ) ≤ function (endChart.chart.symm point) := by
  obtain ⟨barrier, hbarrier, hbarrierPositive, hbarrierDecay, lowerConstant, hlowerConstant,
      radius, hradius, hrend, hbarrierTail⟩ :=
    endChart.exists_smooth_exterior_laplacian_subbarrier data hdecay
  have hcompact : IsCompact (endChart.outerTail radius)ᶜ :=
    endChart.isCompact_compl_outerTail data hdecay hcoreNonempty hrend
  have hratio : Continuous (fun point => function point / barrier point) :=
    hfunction.continuous.div hbarrier.continuous (fun point => (hbarrierPositive point).1.ne')
  obtain ⟨scalar, hscalar, hminimumRatio⟩ := hcompact.exists_forall_le' hratio.continuousOn
    (fun point _ => div_pos (hpositive point) (hbarrierPositive point).1)
  have hinside (point : M) (hpoint : point ∈ (endChart.outerTail radius)ᶜ) :
      scalar * barrier point ≤ function point :=
    (le_div_iff₀ (hbarrierPositive point).1).mp (hminimumRatio point hpoint)
  have hbarrierLimit : Tendsto barrier (cocompact M) (𝓝 0) :=
    (endChart.tendsto_cocompact_iff_coordinates data hdecay hcoreNonempty barrier 0).mpr
      (hbarrierDecay.tendsto_zero (by norm_num))
  have hdifferenceLimit : Tendsto (fun point => function point - scalar * barrier point)
      (cocompact M) (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using hlimit.sub (hbarrierLimit.const_mul scalar)
  have hscaledSmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun point => scalar * barrier point) :=
    contMDiff_const.mul hbarrier
  have hbound (point : M) : scalar * barrier point ≤ function point := by
    by_contra horder
    have hnegative : function point - scalar * barrier point < 0 := by linarith
    obtain ⟨minimum, hminimum, hminimumNegative⟩ := exists_negative_global_minimum
      (fun point => function point - scalar * barrier point)
      (hfunction.continuous.sub hscaledSmooth.continuous) hdifferenceLimit point hnegative
    have hnotCore : minimum ∉ (endChart.outerTail radius)ᶜ := by
      intro hmember
      have := hinside minimum hmember
      linarith
    have htail : minimum ∈ endChart.outerTail radius := by simpa only [mem_compl_iff, not_not] using hnotCore
    have hsource := endChart.outerTail_subset_source hrend htail
    have hcoordinate : radius < ‖endChart.chart minimum‖ := by
      by_contra hnot
      exact hnotCore ((endChart.mem_compl_outerTail_iff_norm_le hrend hsource).mpr (le_of_not_gt hnot))
    have hbarrierLaplacian : 0 < data.laplacian barrier minimum := by
      simpa only [endChart.chart.left_inv hsource] using (hbarrierTail (endChart.chart minimum) hcoordinate).2
    have hnonnegative := data.laplacian_nonneg_at_interior_minimum
      (fun point => function point - scalar * barrier point) (hfunction.sub hscaledSmooth)
      (endChart.source_subset_interior hsource) (hminimum.isLocalMin (by simp))
    have hscaledLaplacian : data.laplacian (fun point => scalar * barrier point) minimum =
        scalar * data.laplacian barrier minimum := by
      simpa only [zero_add] using data.laplacian_affine barrier hbarrier 0 scalar minimum
    rw [data.laplacian_sub function (fun point => scalar * barrier point) hfunction hscaledSmooth,
      hscaledLaplacian] at hnonnegative
    have hfunctionLaplacian := hlaplacian minimum (endChart.source_subset_interior hsource)
    have hproduct := mul_pos hscalar hbarrierLaplacian
    linarith
  refine ⟨scalar * lowerConstant, mul_pos hscalar hlowerConstant, radius, hradius, hrend, ?_⟩
  intro point hpoint
  calc
    scalar * lowerConstant * ‖point‖ ^ (-1 : ℝ) =
        scalar * (lowerConstant * ‖point‖ ^ (-1 : ℝ)) := by ring
    _ ≤ scalar * barrier (endChart.chart.symm point) :=
      mul_le_mul_of_nonneg_left (hbarrierTail point hpoint).1 hscalar.le
    _ ≤ function (endChart.chart.symm point) := hbound _

end AsymptoticEnd

namespace ScalarEquationCoefficients

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {endChart : AsymptoticEnd M} {data : SmoothInitialData M}

theorem inverse_radius_lower_bound_of_positive_solution
    (coefficients : ScalarEquationCoefficients endChart data)
    (hdecay : endChart.HasRequiredDecay data) (hcoreNonempty : endChart.compactSet.Nonempty)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hpositive : ∀ point, 0 < function point)
    (hlimit : Tendsto function (cocompact M) (𝓝 0))
    (hequation : ∀ point, data.laplacian function point + data.regularizedLaplacianSource function
      coefficients.drift coefficients.regularizer coefficients.forcing point = 0) :
    ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
      ∀ point : SpatialPoint, radius < ‖point‖ →
        constant * ‖point‖ ^ (-1 : ℝ) ≤ function (endChart.chart.symm point) :=
  endChart.exists_inverse_radius_lower_bound_of_positive_superharmonic data hdecay hcoreNonempty
    function hfunction hpositive hlimit (fun point _ => coefficients.laplacian_neg_of_equation function hequation point)

end ScalarEquationCoefficients

end

end JSPPenrose
