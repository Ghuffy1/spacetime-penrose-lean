module

public import JSPPenrose.BoundedMetricWeakDerivative
public import JSPPenrose.WeakVectorTruncation

/-!
The regularized metric source of an H1 vector has an L2 weak derivative.
Componentwise truncation makes the bounded-vector chain rule available.
Its derivative has a fixed linear majorant, so the pointwise eventual
agreement of both vector fields and their weak derivatives passes the
identity to the original unbounded vector.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff NNReal ENNReal BigOperators RealInnerProductSpace

namespace JSPPenrose.WeakRegularizedSource

open EllipticPdes

theorem metricSourceWeakDerivative_aestronglyMeasurable
    {region : Opens SpatialPoint}
    (coefficient : TensorField) (vector : SpatialPoint → SpatialPoint)
    (regularizer weight forcing : SpatialPoint → ℝ)
    (coefficientDerivative : SpatialIndex → SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (vectorDerivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (regularizerDerivative weightDerivative forcingDerivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hcoefficient : ∀ first second, AEStronglyMeasurable
      (fun point => coefficient point first second) (volume.restrict region))
    (hvector : AEStronglyMeasurable vector (volume.restrict region))
    (hregularizer : AEStronglyMeasurable regularizer (volume.restrict region))
    (hweight : AEStronglyMeasurable weight (volume.restrict region))
    (hcoefficientDerivative : ∀ first second, AEStronglyMeasurable
      (coefficientDerivative first second) (volume.restrict region))
    (hvectorDerivative : ∀ index, AEStronglyMeasurable (vectorDerivative index) (volume.restrict region))
    (hregularizerDerivative : AEStronglyMeasurable regularizerDerivative (volume.restrict region))
    (hweightDerivative : AEStronglyMeasurable weightDerivative (volume.restrict region))
    (hforcingDerivative : AEStronglyMeasurable forcingDerivative (volume.restrict region)) :
    AEStronglyMeasurable (metricSourceWeakDerivative coefficient vector regularizer weight forcing
      coefficientDerivative vectorDerivative regularizerDerivative weightDerivative forcingDerivative)
      (volume.restrict region) := by
  have hv (index : SpatialIndex) : AEStronglyMeasurable (fun point => vector point index)
      (volume.restrict region) := (EuclideanSpace.proj index).continuous.comp_aestronglyMeasurable hvector
  have hr : AEStronglyMeasurable (fun point => RegularizedNorm.metricValue
      (Elliptic.matrixCLM (coefficient point)) (vector point) (regularizer point))
      (volume.restrict region) := by
    have hquadratic : AEStronglyMeasurable
        (fun point => ∑ first : SpatialIndex, ∑ second : SpatialIndex,
          coefficient point first second * vector point first * vector point second)
        (volume.restrict region) := by fun_prop
    simp_rw [coordinate_quadratic_eq_inner] at hquadratic
    exact Real.continuous_sqrt.comp_aestronglyMeasurable (hquadratic.add (hregularizer.pow 2))
  have hradicand : AEStronglyMeasurable
      (metricRadicandWeakDerivative coefficient vector regularizer coefficientDerivative
        vectorDerivative regularizerDerivative) (volume.restrict region) := by
    unfold metricRadicandWeakDerivative
    fun_prop
  have hreciprocal : AEStronglyMeasurable (fun point =>
      1 / (2 * RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient point))
        (vector point) (regularizer point))) (volume.restrict region) := by
    exact aestronglyMeasurable_const.div₀ (aestronglyMeasurable_const.mul hr)
  exact ((hweight.smul (hreciprocal.smul hradicand)).add (hr.smul hweightDerivative)).add hforcingDerivative

theorem unbounded_metric_source_hasWeakFDerivOn
    {region : Opens SpatialPoint} [IsFiniteMeasure (volume.restrict (region : Set SpatialPoint))]
    (coefficient : TensorField) (vector : SpatialPoint → SpatialPoint)
    (regularizer weight forcing : SpatialPoint → ℝ)
    (coefficientDerivative : SpatialIndex → SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (vectorDerivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (regularizerDerivative weightDerivative forcingDerivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hcoefficient : ∀ first second, HasWeakFDerivOn region
      (fun point => coefficient point first second) (coefficientDerivative first second) volume)
    (hvector : ∀ index, HasWeakFDerivOn region
      (fun point => vector point index) (vectorDerivative index) volume)
    (hregularizer : HasWeakFDerivOn region regularizer regularizerDerivative volume)
    (hweight : HasWeakFDerivOn region weight weightDerivative volume)
    (hforcing : HasWeakFDerivOn region forcing forcingDerivative volume)
    (hvectorL2 : MemLp vector 2 (volume.restrict region))
    (hcoefficientL2 : ∀ first second, MemLp (coefficientDerivative first second) 2 (volume.restrict region))
    (hvectorDerivativeL2 : ∀ index, MemLp (vectorDerivative index) 2 (volume.restrict region))
    (hregularizerL2 : MemLp regularizerDerivative 2 (volume.restrict region))
    (ellipticity bound lower : ℝ) (hellipticity : 0 < ellipticity)
    (hbound : 0 ≤ bound) (hlower : 0 < lower)
    (hcoefficientBound : ∀ first second, ∀ᵐ point ∂volume.restrict region,
      |coefficient point first second| ≤ bound)
    (hderivativeBound : ∀ first second, ∀ᵐ point ∂volume.restrict region,
      ‖coefficientDerivative first second point‖ ≤ bound)
    (hoperatorBound : ∀ᵐ point ∂volume.restrict region,
      ‖Elliptic.matrixCLM (coefficient point)‖ ≤ bound)
    (hregularizerBound : ∀ᵐ point ∂volume.restrict region, |regularizer point| ≤ bound)
    (hregularizerLower : ∀ᵐ point ∂volume.restrict region, lower ≤ regularizer point ^ 2)
    (hweightBound : ∀ᵐ point ∂volume.restrict region, |weight point| ≤ bound)
    (hforcingBound : ∀ᵐ point ∂volume.restrict region, |forcing point| ≤ bound)
    (hregularizerDerivativeBound : ∀ᵐ point ∂volume.restrict region,
      ‖regularizerDerivative point‖ ≤ bound)
    (hweightDerivativeBound : ∀ᵐ point ∂volume.restrict region, ‖weightDerivative point‖ ≤ bound)
    (hforcingDerivativeBound : ∀ᵐ point ∂volume.restrict region, ‖forcingDerivative point‖ ≤ bound)
    (hcoercive : ∀ᵐ point ∂volume.restrict region, ∀ value : SpatialPoint,
      ellipticity * ‖value‖ ^ 2 ≤ ⟪Elliptic.matrixCLM (coefficient point) value, value⟫) :
    HasWeakFDerivOn region
      (fun point => weight point * RegularizedNorm.metricValue
        (Elliptic.matrixCLM (coefficient point)) (vector point) (regularizer point) + forcing point)
      (metricSourceWeakDerivative coefficient vector regularizer weight forcing
        coefficientDerivative vectorDerivative regularizerDerivative weightDerivative forcingDerivative) volume ∧
      MemLp (fun point => weight point * RegularizedNorm.metricValue
        (Elliptic.matrixCLM (coefficient point)) (vector point) (regularizer point) + forcing point)
        2 (volume.restrict region) ∧
      MemLp (metricSourceWeakDerivative coefficient vector regularizer weight forcing
        coefficientDerivative vectorDerivative regularizerDerivative weightDerivative forcingDerivative)
        2 (volume.restrict region) := by
  let source := fun point => weight point * RegularizedNorm.metricValue
    (Elliptic.matrixCLM (coefficient point)) (vector point) (regularizer point) + forcing point
  let derivative := metricSourceWeakDerivative coefficient vector regularizer weight forcing
    coefficientDerivative vectorDerivative regularizerDerivative weightDerivative forcingDerivative
  let truncated (index : ℕ) := truncatedSpatialVector (index : ℝ) vector
  let truncatedDerivative (index : ℕ) := truncatedSpatialDerivative (index : ℝ) vector vectorDerivative
  let approximant (index : ℕ) := fun point => weight point * RegularizedNorm.metricValue
    (Elliptic.matrixCLM (coefficient point)) (truncated index point) (regularizer point) + forcing point
  let approximantDerivative (index : ℕ) := metricSourceWeakDerivative coefficient (truncated index)
    regularizer weight forcing coefficientDerivative (truncatedDerivative index)
    regularizerDerivative weightDerivative forcingDerivative
  let derivativeConstant := 9 * bound ^ 2 / Real.sqrt ellipticity + bound * Real.sqrt bound +
    2 * bound ^ 2 + bound
  let size := fun point => 1 + ‖vector point‖ + ∑ index : SpatialIndex, ‖vectorDerivative index point‖
  let valueMajorant := fun point => bound * (Real.sqrt bound * ‖vector point‖ + bound) + bound
  let derivativeMajorant := fun point => derivativeConstant * size point
  have hv (index : SpatialIndex) : AEStronglyMeasurable (fun point => vector point index)
      (volume.restrict region) := (EuclideanSpace.proj index).continuous.comp_aestronglyMeasurable
        hvectorL2.aestronglyMeasurable
  have hc (first second : SpatialIndex) := (hcoefficient first second 0).locallyIntegrableOn_fun.aestronglyMeasurable
  have he := (hregularizer 0).locallyIntegrableOn_fun.aestronglyMeasurable
  have hw := (hweight 0).locallyIntegrableOn_fun.aestronglyMeasurable
  have hf := (hforcing 0).locallyIntegrableOn_fun.aestronglyMeasurable
  have hdw := hweight.locallyIntegrableOn.aestronglyMeasurable
  have hdf := hforcing.locallyIntegrableOn.aestronglyMeasurable
  have hsourceMeasurable : AEStronglyMeasurable source (volume.restrict region) := by
    have hquadratic : AEStronglyMeasurable
        (fun point => ∑ first : SpatialIndex, ∑ second : SpatialIndex,
          coefficient point first second * vector point first * vector point second)
        (volume.restrict region) := by fun_prop
    simp_rw [coordinate_quadratic_eq_inner] at hquadratic
    have hnorm : AEStronglyMeasurable (fun point => RegularizedNorm.metricValue
        (Elliptic.matrixCLM (coefficient point)) (vector point) (regularizer point))
        (volume.restrict region) :=
      Real.continuous_sqrt.comp_aestronglyMeasurable (hquadratic.add (he.pow 2))
    exact (hw.mul hnorm).add hf
  have hderivativeMeasurable : AEStronglyMeasurable derivative (volume.restrict region) :=
    metricSourceWeakDerivative_aestronglyMeasurable coefficient vector regularizer weight forcing
      coefficientDerivative vectorDerivative regularizerDerivative weightDerivative forcingDerivative
      hc hvectorL2.aestronglyMeasurable he hw (fun first second => (hcoefficientL2 first second).aestronglyMeasurable)
      (fun index => (hvectorDerivativeL2 index).aestronglyMeasurable) hregularizerL2.aestronglyMeasurable hdw hdf
  have hweak (index : ℕ) : HasWeakFDerivOn region (approximant index) (approximantDerivative index) volume := by
    apply bounded_metric_source_hasWeakFDerivOn coefficient (truncated index) regularizer weight forcing
      coefficientDerivative (truncatedDerivative index) regularizerDerivative weightDerivative forcingDerivative
      hcoefficient (truncatedSpatialVector_weak vector vectorDerivative hvector (index : ℝ) (by positivity))
      hregularizer hweight hforcing hcoefficientL2
      (truncatedSpatialDerivative_memLp (index : ℝ) (by positivity) vector vectorDerivative hv hvectorDerivativeL2)
      hregularizerL2 (max bound (index : ℝ)) lower (by positivity) hlower
    · exact fun first second => (hcoefficientBound first second).mono fun _ hp => hp.trans (le_max_left _ _)
    · exact fun direction => Eventually.of_forall fun point =>
        (truncatedSpatialVector_component_bound (index : ℝ) (by positivity) vector point direction).trans
          (le_max_right _ _)
    · exact hregularizerBound.mono fun _ hp => hp.trans (le_max_left _ _)
    · exact hweightBound.mono fun _ hp => hp.trans (le_max_left _ _)
    · filter_upwards [hcoercive, hregularizerLower] with point hpoint hepoint
      exact hepoint.trans (le_add_of_nonneg_left
        ((mul_nonneg hellipticity.le (sq_nonneg _)).trans (hpoint (truncated index point))))
  have hsizeLp : MemLp size 2 (volume.restrict region) := by
    exact (memLp_const (1 : ℝ)).add hvectorL2.norm |>.add
      (memLp_finsetSum Finset.univ (fun index _ => (hvectorDerivativeL2 index).norm))
  have hvalueMajorant : MemLp valueMajorant 2 (volume.restrict region) := by
    exact ((hvectorL2.norm.const_mul (Real.sqrt bound)).add (memLp_const bound)).const_mul bound |>.add
      (memLp_const bound)
  have hderivativeMajorant : MemLp derivativeMajorant 2 (volume.restrict region) := hsizeLp.const_mul derivativeConstant
  have hpointwise (index : ℕ) : ∀ᵐ point ∂volume.restrict region,
      |approximant index point| ≤ ‖valueMajorant point‖ ∧
        ‖approximantDerivative index point‖ ≤ ‖derivativeMajorant point‖ := by
    filter_upwards [ae_all_iff.mpr (fun first => ae_all_iff.mpr (hcoefficientBound first)),
      ae_all_iff.mpr (fun first => ae_all_iff.mpr (hderivativeBound first)),
      hoperatorBound, hregularizerBound, hregularizerLower, hweightBound, hforcingBound,
      hregularizerDerivativeBound, hweightDerivativeBound, hforcingDerivativeBound, hcoercive]
      with point hcoefficientPoint hderivativePoint hop hepoint hepositive hwpoint hfpoint hde hdwpoint hdfpoint hpositive
    have hezero : regularizer point ≠ 0 := by
      intro hzero
      rw [hzero, zero_pow two_ne_zero] at hepositive
      exact (not_le_of_gt hlower) hepositive
    have hvectorBound := truncatedSpatialVector_norm_le (index : ℝ) (by positivity) vector point
    have hderivativeSum : (∑ direction : SpatialIndex, ‖truncatedDerivative index direction point‖) ≤
        ∑ direction : SpatialIndex, ‖vectorDerivative direction point‖ :=
      Finset.sum_le_sum (fun direction _ => truncatedSpatialDerivative_le (index : ℝ)
        (by positivity) vector vectorDerivative point direction)
    constructor
    · have hmetric := RegularizedNorm.metricValue_le_operator_bound
        (Elliptic.matrixCLM (coefficient point)) (truncated index point) (regularizer point)
        bound hbound hop
      have hmajorantNonnegative : 0 ≤ valueMajorant point := by dsimp only [valueMajorant]; positivity
      have hmetricNonnegative : 0 ≤ RegularizedNorm.metricValue
          (Elliptic.matrixCLM (coefficient point)) (truncated index point) (regularizer point) :=
        Real.sqrt_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hmajorantNonnegative]
      exact (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_nonneg hmetricNonnegative]
        exact add_le_add (mul_le_mul hwpoint
          (hmetric.trans (add_le_add
            (mul_le_mul_of_nonneg_left hvectorBound (Real.sqrt_nonneg _)) hepoint))
          hmetricNonnegative hbound) hfpoint)
    · have hgrowth := metricSourceWeakDerivative_linear_growth coefficient (truncated index)
        regularizer weight forcing coefficientDerivative (truncatedDerivative index)
        regularizerDerivative weightDerivative forcingDerivative point ellipticity bound
        hellipticity hbound hcoefficientPoint hderivativePoint hop hwpoint hepoint hde hdwpoint hdfpoint
        (hpositive (truncated index point)) hezero
      have hconstant : 0 ≤ derivativeConstant := by dsimp only [derivativeConstant]; positivity
      have hmajorantNonnegative : 0 ≤ derivativeMajorant point := by dsimp only [derivativeMajorant, size]; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hmajorantNonnegative]
      exact hgrowth.trans (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add le_rfl hvectorBound) hderivativeSum) hconstant)
  have hsourceLimit : ∀ᵐ point ∂volume.restrict region,
      Tendsto (fun index => approximant index point) atTop (𝓝 (source point)) := by
    exact Eventually.of_forall fun point => tendsto_nhds_of_eventually_eq
      ((truncatedSpatialVector_eventually_eq vector point).mono fun index hindex => by
        simp only [approximant, source, truncated, hindex])
  have hderivativeLimit : ∀ᵐ point ∂volume.restrict region,
      Tendsto (fun index => approximantDerivative index point) atTop (𝓝 (derivative point)) := by
    refine Eventually.of_forall fun point => tendsto_nhds_of_eventually_eq ?_
    filter_upwards [truncatedSpatialVector_eventually_eq vector point,
      truncatedSpatialDerivative_eventually_eq vector vectorDerivative point] with index hv hd
    have hderivativeEntry (direction : SpatialIndex) :
        truncatedDerivative index direction point = vectorDerivative direction point :=
      congrFun hd direction
    simp only [approximantDerivative, derivative, metricSourceWeakDerivative, metricRadicandWeakDerivative,
      show truncated index point = vector point from hv, hderivativeEntry]
  have hsourceBound : ∀ᵐ point ∂volume.restrict region, ‖source point‖ ≤ valueMajorant point := by
    filter_upwards [ae_all_iff.mpr (fun index => (hpointwise index).mono fun _ hp => hp.1), hsourceLimit]
      with point hbound hlimit
    have hnonnegative : 0 ≤ valueMajorant point := by dsimp only [valueMajorant]; positivity
    simp only [Real.norm_eq_abs, abs_of_nonneg hnonnegative] at hbound
    simpa only [Real.norm_eq_abs] using le_of_tendsto (continuous_norm.tendsto _ |>.comp hlimit)
      (Eventually.of_forall hbound)
  have hderivativeBound : ∀ᵐ point ∂volume.restrict region, ‖derivative point‖ ≤ derivativeMajorant point := by
    filter_upwards [ae_all_iff.mpr (fun index => (hpointwise index).mono fun _ hp => hp.2), hderivativeLimit]
      with point hbound hlimit
    have hnonnegative : 0 ≤ derivativeMajorant point := by dsimp only [derivativeMajorant, derivativeConstant, size]; positivity
    simp only [Real.norm_eq_abs, abs_of_nonneg hnonnegative] at hbound
    exact le_of_tendsto (continuous_norm.tendsto _ |>.comp hlimit) (Eventually.of_forall hbound)
  have hsourceLp : MemLp source 2 (volume.restrict region) :=
    hvalueMajorant.of_le hsourceMeasurable (hsourceBound.mono fun point hpoint =>
      hpoint.trans (le_abs_self _))
  have hderivativeLp : MemLp derivative 2 (volume.restrict region) :=
    hderivativeMajorant.of_le hderivativeMeasurable (hderivativeBound.mono fun point hpoint =>
      hpoint.trans (le_abs_self _))
  refine ⟨?_, hsourceLp, hderivativeLp⟩
  apply weakFDerivOn_of_dominated_sequence hweak (hsourceLp.integrable (by norm_num))
    (hderivativeLp.integrable (by norm_num)) (hvalueMajorant.integrable (by norm_num))
    (hderivativeMajorant.integrable (by norm_num))
  · intro index
    filter_upwards [(hpointwise index).mono fun _ hp => hp.1] with point hpoint
    have hnonnegative : 0 ≤ valueMajorant point := by dsimp only [valueMajorant]; positivity
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnonnegative] using hpoint
  · intro index
    filter_upwards [(hpointwise index).mono fun _ hp => hp.2] with point hpoint
    have hnonnegative : 0 ≤ derivativeMajorant point := by dsimp only [derivativeMajorant, derivativeConstant, size]; positivity
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnonnegative] using hpoint
  · exact hsourceLimit
  · exact hderivativeLimit

end JSPPenrose.WeakRegularizedSource
