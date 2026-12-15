module

public import JSPPenrose.MetricRegularizedSourceL2

/-!
Normalization of the actual inverse-metric gradient source. The homogeneous
limit retains the variable positive quadratic form. The error is bounded
in L2 by a fixed multiple of the reciprocal normalization size.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal RealInnerProductSpace

namespace JSPPenrose.RegularizedNorm

private theorem metricValue_eq_value_sqrt
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint) (vector : SpatialPoint)
    (regularizer : ℝ) (hquadratic : 0 ≤ ⟪coefficient vector, vector⟫) :
    metricValue coefficient vector regularizer =
      value regularizer (Real.sqrt ⟪coefficient vector, vector⟫) := by
  unfold metricValue value
  rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hquadratic]

theorem metricValue_regularizer_abs_sub_le
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint) (vector : SpatialPoint)
    (first second : ℝ) (hquadratic : 0 ≤ ⟪coefficient vector, vector⟫) :
    |metricValue coefficient vector first - metricValue coefficient vector second| ≤
      |first - second| := by
  rw [metricValue_eq_value_sqrt coefficient vector first hquadratic,
    metricValue_eq_value_sqrt coefficient vector second hquadratic]
  simpa only [sub_self, norm_zero, zero_add] using
    value_abs_sub_le_norm_add_abs (Real.sqrt ⟪coefficient vector, vector⟫)
      (Real.sqrt ⟪coefficient vector, vector⟫) first second

theorem metricValue_lipschitzWith
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint)
    (regularizer ellipticity bound : ℝ)
    (hellipticity : 0 < ellipticity) (hbound : 0 ≤ bound)
    (hcoercive : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ ⟪coefficient vector, vector⟫)
    (hcoefficient : ‖coefficient‖ ≤ bound) :
    LipschitzWith (Real.toNNReal (bound / Real.sqrt ellipticity))
      (fun vector => metricValue coefficient vector regularizer) := by
  by_cases hregularizer : regularizer = 0
  · subst regularizer
    have hconstant : 0 ≤ bound / Real.sqrt ellipticity :=
      div_nonneg hbound (Real.sqrt_nonneg _)
    have hquadratic (vector : SpatialPoint) : 0 ≤ ⟪coefficient vector, vector⟫ :=
      (mul_nonneg hellipticity.le (sq_nonneg _)).trans (hcoercive vector)
    apply LipschitzWith.of_dist_le_mul
    intro first second
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hconstant]
    apply _root_.le_of_forall_pos_le_add
    intro epsilon hepsilon
    let delta := epsilon / 2
    have hdelta : 0 < delta := div_pos hepsilon (by norm_num)
    have hfirst := metricValue_regularizer_abs_sub_le coefficient first 0 delta (hquadratic first)
    have hsecond := metricValue_regularizer_abs_sub_le coefficient second delta 0 (hquadratic second)
    have hmiddle := (metricValue_lipschitzWith_of_nonzero coefficient delta ellipticity bound
      hdelta.ne' hellipticity hbound hcoercive hcoefficient).dist_le_mul first second
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hconstant] at hmiddle
    have htriangle := (abs_sub_le (metricValue coefficient first 0)
      (metricValue coefficient first delta) (metricValue coefficient second 0)).trans
        (add_le_add le_rfl (abs_sub_le (metricValue coefficient first delta)
          (metricValue coefficient second delta) (metricValue coefficient second 0)))
    rw [zero_sub, abs_neg, abs_of_pos hdelta] at hfirst
    rw [sub_zero, abs_of_pos hdelta] at hsecond
    dsimp only [delta] at hfirst hsecond
    linarith
  · exact metricValue_lipschitzWith_of_nonzero coefficient regularizer ellipticity bound
      hregularizer hellipticity hbound hcoercive hcoefficient

theorem metricValue_abs_sub_le_vector_regularizer
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint)
    (first second : SpatialPoint) (firstRegularizer secondRegularizer ellipticity bound : ℝ)
    (hellipticity : 0 < ellipticity) (hbound : 0 ≤ bound)
    (hcoercive : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ ⟪coefficient vector, vector⟫)
    (hcoefficient : ‖coefficient‖ ≤ bound) :
    |metricValue coefficient first firstRegularizer -
        metricValue coefficient second secondRegularizer| ≤
      bound / Real.sqrt ellipticity * ‖first - second‖ +
        |firstRegularizer - secondRegularizer| := by
  have hvector := (metricValue_lipschitzWith coefficient firstRegularizer ellipticity bound
    hellipticity hbound hcoercive hcoefficient).dist_le_mul first second
  rw [Real.dist_eq, dist_eq_norm,
    Real.coe_toNNReal _ (div_nonneg hbound (Real.sqrt_nonneg _))] at hvector
  have hregularizer := metricValue_regularizer_abs_sub_le coefficient second
    firstRegularizer secondRegularizer
    ((mul_nonneg hellipticity.le (sq_nonneg _)).trans (hcoercive second))
  exact (abs_sub_le (metricValue coefficient first firstRegularizer)
    (metricValue coefficient second firstRegularizer)
    (metricValue coefficient second secondRegularizer)).trans
      (add_le_add hvector hregularizer)

theorem metricValue_smul
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint) (vector : SpatialPoint)
    (regularizer scalar : ℝ) :
    metricValue coefficient (scalar • vector) (scalar * regularizer) =
      |scalar| * metricValue coefficient vector regularizer := by
  unfold metricValue
  rw [map_smul, real_inner_smul_left, real_inner_smul_right]
  have hfactor : scalar * (scalar * ⟪coefficient vector, vector⟫) +
      (scalar * regularizer) ^ 2 =
        scalar ^ 2 * (⟪coefficient vector, vector⟫ + regularizer ^ 2) := by ring
  rw [hfactor, Real.sqrt_mul (sq_nonneg scalar), Real.sqrt_sq_eq_abs]

theorem weighted_metricValue_normalization_error
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint) (vector lift : SpatialPoint)
    (regularizer forcing weight size ellipticity bound : ℝ)
    (hsize : 0 < size) (hellipticity : 0 < ellipticity) (hbound : 0 ≤ bound)
    (hcoercive : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ ⟪coefficient vector, vector⟫)
    (hcoefficient : ‖coefficient‖ ≤ bound) :
    |size⁻¹ * (weight * metricValue coefficient (size • vector + lift) regularizer + forcing) -
        weight * metricValue coefficient vector 0| ≤
      size⁻¹ * (|weight| * (bound / Real.sqrt ellipticity * ‖lift‖ + |regularizer|) + |forcing|) := by
  have hmetric := metricValue_abs_sub_le_vector_regularizer coefficient
    (size • vector + lift) (size • vector) regularizer 0 ellipticity bound
    hellipticity hbound hcoercive hcoefficient
  simp only [add_sub_cancel_left, sub_zero] at hmetric
  have hhomogeneous : metricValue coefficient (size • vector) 0 =
      size * metricValue coefficient vector 0 := by
    simpa only [mul_zero, abs_of_pos hsize] using metricValue_smul coefficient vector 0 size
  have hidentity : size⁻¹ *
      (weight * metricValue coefficient (size • vector + lift) regularizer + forcing) -
        weight * metricValue coefficient vector 0 =
      size⁻¹ * (weight * (metricValue coefficient (size • vector + lift) regularizer -
        metricValue coefficient (size • vector) 0) + forcing) := by
    rw [hhomogeneous]
    field_simp [hsize.ne']
    ring
  rw [hidentity, abs_mul, abs_of_pos (inv_pos.mpr hsize)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hsize.le)
  exact (abs_add_le _ _).trans (by
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hmetric (abs_nonneg weight)) le_rfl)

variable {X : Type*} [MeasurableSpace X] {measure : Measure X}

def homogeneousMetricSourceL2
    (coefficient : X → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : AEStronglyMeasurable coefficient measure)
    (coefficientBound : ℝ) (hcoefficientNonnegative : 0 ≤ coefficientBound)
    (hcoefficientBound : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ coefficientBound)
    (weight : X → ℝ) (hweight : AEStronglyMeasurable weight measure)
    (weightBound : ℝ) (hweightBound : ∀ᵐ point ∂measure, |weight point| ≤ weightBound)
    (vector : Lp SpatialPoint 2 measure) : Lp ℝ 2 measure :=
  weightedMetricValueL2 coefficient hcoefficient coefficientBound hcoefficientNonnegative
    hcoefficientBound weight hweight weightBound hweightBound 0 0 vector

theorem homogeneousMetricSourceL2_coeFn
    (coefficient : X → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : AEStronglyMeasurable coefficient measure)
    (coefficientBound : ℝ) (hcoefficientNonnegative : 0 ≤ coefficientBound)
    (hcoefficientBound : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ coefficientBound)
    (weight : X → ℝ) (hweight : AEStronglyMeasurable weight measure)
    (weightBound : ℝ) (hweightBound : ∀ᵐ point ∂measure, |weight point| ≤ weightBound)
    (vector : Lp SpatialPoint 2 measure) :
    homogeneousMetricSourceL2 coefficient hcoefficient coefficientBound hcoefficientNonnegative
      hcoefficientBound weight hweight weightBound hweightBound vector =ᵐ[measure]
      fun point => weight point * metricValue (coefficient point) (vector point) 0 := by
  filter_upwards [weightedMetricValueL2_coeFn coefficient hcoefficient coefficientBound
    hcoefficientNonnegative hcoefficientBound weight hweight weightBound hweightBound 0 0 vector,
    Lp.coeFn_zero ℝ (2 : ℝ≥0∞) measure] with point hpoint hzero
  simpa only [homogeneousMetricSourceL2, hzero, Pi.zero_apply, add_zero] using hpoint

theorem homogeneousMetricSourceL2_ae_bound
    (coefficient : X → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : AEStronglyMeasurable coefficient measure)
    (coefficientBound : ℝ) (hcoefficientNonnegative : 0 ≤ coefficientBound)
    (hcoefficientBound : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ coefficientBound)
    (weight : X → ℝ) (hweight : AEStronglyMeasurable weight measure)
    (weightBound : ℝ) (hweightNonnegative : 0 ≤ weightBound)
    (hweightBound : ∀ᵐ point ∂measure, |weight point| ≤ weightBound)
    (vector : Lp SpatialPoint 2 measure) :
    ∀ᵐ point ∂measure,
      |homogeneousMetricSourceL2 coefficient hcoefficient coefficientBound hcoefficientNonnegative
        hcoefficientBound weight hweight weightBound hweightBound vector point| ≤
      (weightBound * Real.sqrt coefficientBound) * ‖vector point‖ := by
  filter_upwards [homogeneousMetricSourceL2_coeFn coefficient hcoefficient coefficientBound
    hcoefficientNonnegative hcoefficientBound weight hweight weightBound hweightBound vector,
    hcoefficientBound, hweightBound] with point hpoint hnorm hweightPoint
  have hnonnegative : 0 ≤ metricValue (coefficient point) (vector point) 0 :=
    Real.sqrt_nonneg _
  rw [hpoint, abs_mul, abs_of_nonneg hnonnegative]
  have hmetric := metricValue_le_operator_bound (coefficient point) (vector point) 0
    coefficientBound hcoefficientNonnegative hnorm
  simp only [abs_zero, add_zero] at hmetric
  exact (mul_le_mul hweightPoint hmetric hnonnegative hweightNonnegative).trans_eq
    (mul_assoc _ _ _).symm

theorem homogeneousMetricSourceL2_norm_le
    (coefficient : X → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : AEStronglyMeasurable coefficient measure)
    (coefficientBound : ℝ) (hcoefficientNonnegative : 0 ≤ coefficientBound)
    (hcoefficientBound : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ coefficientBound)
    (weight : X → ℝ) (hweight : AEStronglyMeasurable weight measure)
    (weightBound : ℝ) (hweightNonnegative : 0 ≤ weightBound)
    (hweightBound : ∀ᵐ point ∂measure, |weight point| ≤ weightBound)
    (vector : Lp SpatialPoint 2 measure) :
    ‖homogeneousMetricSourceL2 coefficient hcoefficient coefficientBound hcoefficientNonnegative
        hcoefficientBound weight hweight weightBound hweightBound vector‖ ≤
      (weightBound * Real.sqrt coefficientBound) * ‖vector‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  simpa only [Real.norm_eq_abs] using homogeneousMetricSourceL2_ae_bound coefficient hcoefficient
    coefficientBound hcoefficientNonnegative hcoefficientBound weight hweight weightBound
    hweightNonnegative hweightBound vector

theorem homogeneousMetricSourceL2_lipschitzWith
    (coefficient : X → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : AEStronglyMeasurable coefficient measure)
    (ellipticity coefficientBound : ℝ) (hellipticity : 0 < ellipticity)
    (hcoefficientNonnegative : 0 ≤ coefficientBound)
    (hcoefficientBound : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ coefficientBound)
    (hcoercive : ∀ᵐ point ∂measure, ∀ vector,
      ellipticity * ‖vector‖ ^ 2 ≤ ⟪coefficient point vector, vector⟫)
    (weight : X → ℝ) (hweight : AEStronglyMeasurable weight measure)
    (weightBound : ℝ) (hweightNonnegative : 0 ≤ weightBound)
    (hweightBound : ∀ᵐ point ∂measure, |weight point| ≤ weightBound) :
    LipschitzWith (Real.toNNReal (weightBound * (coefficientBound / Real.sqrt ellipticity)))
      (homogeneousMetricSourceL2 coefficient hcoefficient coefficientBound hcoefficientNonnegative
        hcoefficientBound weight hweight weightBound hweightBound) := by
  have hconstant : 0 ≤ weightBound * (coefficientBound / Real.sqrt ellipticity) :=
    mul_nonneg hweightNonnegative (div_nonneg hcoefficientNonnegative (Real.sqrt_nonneg _))
  apply LipschitzWith.of_dist_le_mul
  intro first second
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hconstant]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [homogeneousMetricSourceL2_coeFn coefficient hcoefficient coefficientBound
    hcoefficientNonnegative hcoefficientBound weight hweight weightBound hweightBound first,
    homogeneousMetricSourceL2_coeFn coefficient hcoefficient coefficientBound
      hcoefficientNonnegative hcoefficientBound weight hweight weightBound hweightBound second,
    Lp.coeFn_sub (homogeneousMetricSourceL2 coefficient hcoefficient coefficientBound
      hcoefficientNonnegative hcoefficientBound weight hweight weightBound hweightBound first)
      (homogeneousMetricSourceL2 coefficient hcoefficient coefficientBound
        hcoefficientNonnegative hcoefficientBound weight hweight weightBound hweightBound second),
    Lp.coeFn_sub first second, hcoefficientBound, hcoercive, hweightBound]
      with point hfirst hsecond hsub hvectors hnorm hpositive hweightPoint
  simp only [Pi.sub_apply] at hsub hvectors
  rw [hsub, hfirst, hsecond, hvectors, Real.norm_eq_abs]
  have hmetric := (metricValue_lipschitzWith (coefficient point) 0 ellipticity coefficientBound
    hellipticity hcoefficientNonnegative hpositive hnorm).dist_le_mul (first point) (second point)
  rw [Real.dist_eq, dist_eq_norm,
    Real.coe_toNNReal _ (div_nonneg hcoefficientNonnegative (Real.sqrt_nonneg _))] at hmetric
  rw [← mul_sub, abs_mul]
  exact (mul_le_mul hweightPoint hmetric (abs_nonneg _) hweightNonnegative).trans_eq (by ring)

theorem homogeneousMetricSourceL2_zero
    (coefficient : X → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : AEStronglyMeasurable coefficient measure)
    (coefficientBound : ℝ) (hcoefficientNonnegative : 0 ≤ coefficientBound)
    (hcoefficientBound : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ coefficientBound)
    (weight : X → ℝ) (hweight : AEStronglyMeasurable weight measure)
    (weightBound : ℝ) (hweightBound : ∀ᵐ point ∂measure, |weight point| ≤ weightBound) :
    homogeneousMetricSourceL2 coefficient hcoefficient coefficientBound hcoefficientNonnegative
      hcoefficientBound weight hweight weightBound hweightBound 0 = 0 := by
  apply Lp.ext
  filter_upwards [homogeneousMetricSourceL2_coeFn coefficient hcoefficient coefficientBound
    hcoefficientNonnegative hcoefficientBound weight hweight weightBound hweightBound 0,
    Lp.coeFn_zero SpatialPoint (2 : ℝ≥0∞) measure,
    Lp.coeFn_zero ℝ (2 : ℝ≥0∞) measure] with point hsource hvector hzero
  simp only [Pi.zero_apply] at hvector hzero
  rw [hsource, hvector, hzero]
  simp only [metricValue, map_zero, inner_zero_left, zero_pow two_ne_zero,
    add_zero, Real.sqrt_zero, mul_zero]

theorem homogeneousMetricSourceL2_smul
    (coefficient : X → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : AEStronglyMeasurable coefficient measure)
    (coefficientBound : ℝ) (hcoefficientNonnegative : 0 ≤ coefficientBound)
    (hcoefficientBound : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ coefficientBound)
    (weight : X → ℝ) (hweight : AEStronglyMeasurable weight measure)
    (weightBound : ℝ) (hweightBound : ∀ᵐ point ∂measure, |weight point| ≤ weightBound)
    (scalar : ℝ) (hscalar : 0 ≤ scalar) (vector : Lp SpatialPoint 2 measure) :
    homogeneousMetricSourceL2 coefficient hcoefficient coefficientBound hcoefficientNonnegative
      hcoefficientBound weight hweight weightBound hweightBound (scalar • vector) =
    scalar • homogeneousMetricSourceL2 coefficient hcoefficient coefficientBound hcoefficientNonnegative
      hcoefficientBound weight hweight weightBound hweightBound vector := by
  apply Lp.ext
  filter_upwards [homogeneousMetricSourceL2_coeFn coefficient hcoefficient coefficientBound
    hcoefficientNonnegative hcoefficientBound weight hweight weightBound hweightBound (scalar • vector),
    homogeneousMetricSourceL2_coeFn coefficient hcoefficient coefficientBound hcoefficientNonnegative
      hcoefficientBound weight hweight weightBound hweightBound vector,
    Lp.coeFn_smul scalar vector,
    Lp.coeFn_smul scalar (homogeneousMetricSourceL2 coefficient hcoefficient coefficientBound
      hcoefficientNonnegative hcoefficientBound weight hweight weightBound hweightBound vector)]
      with point hsource hbase hvector htarget
  simp only [Pi.smul_apply, smul_eq_mul] at htarget
  simp only [Pi.smul_apply] at hvector
  rw [hsource, hvector, htarget, hbase]
  have hscale : metricValue (coefficient point) (scalar • vector point) 0 =
      scalar * metricValue (coefficient point) (vector point) 0 := by
    simpa only [mul_zero, abs_of_nonneg hscalar] using
      metricValue_smul (coefficient point) (vector point) 0 scalar
  rw [hscale]
  ring

def metricSourceErrorMajorant
    (lipschitz weightBound : ℝ) (lift : Lp SpatialPoint 2 measure)
    (regularizer forcing : Lp ℝ 2 measure) : Lp ℝ 2 measure := by
  have hmajorant : MemLp
      (fun point => weightBound * (lipschitz * ‖lift point‖ + ‖regularizer point‖) +
        ‖forcing point‖) 2 measure := by
    have hsum :=
      ((((Lp.memLp lift).norm.const_mul lipschitz).add (Lp.memLp regularizer).norm).const_mul
        weightBound |>.add (Lp.memLp forcing).norm)
    apply hsum.ae_eq
    exact Eventually.of_forall fun point => by simp only [Pi.add_apply, Pi.mul_apply]
  exact hmajorant.toLp
    (fun point => weightBound * (lipschitz * ‖lift point‖ + ‖regularizer point‖) +
      ‖forcing point‖)

theorem metricSourceErrorMajorant_coeFn
    (lipschitz weightBound : ℝ) (lift : Lp SpatialPoint 2 measure)
    (regularizer forcing : Lp ℝ 2 measure) :
    metricSourceErrorMajorant lipschitz weightBound lift regularizer forcing =ᵐ[measure]
      fun point => weightBound * (lipschitz * ‖lift point‖ + ‖regularizer point‖) +
        ‖forcing point‖ := by
  unfold metricSourceErrorMajorant
  exact MemLp.coeFn_toLp _

theorem weightedMetricValueL2_normalization_error
    (coefficient : X → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : AEStronglyMeasurable coefficient measure)
    (ellipticity coefficientBound : ℝ) (hellipticity : 0 < ellipticity)
    (hcoefficientNonnegative : 0 ≤ coefficientBound)
    (hcoefficientBound : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ coefficientBound)
    (hcoercive : ∀ᵐ point ∂measure, ∀ vector,
      ellipticity * ‖vector‖ ^ 2 ≤ ⟪coefficient point vector, vector⟫)
    (weight : X → ℝ) (hweight : AEStronglyMeasurable weight measure)
    (weightBound : ℝ) (hweightNonnegative : 0 ≤ weightBound)
    (hweightBound : ∀ᵐ point ∂measure, |weight point| ≤ weightBound)
    (regularizer forcing : Lp ℝ 2 measure) (lift vector : Lp SpatialPoint 2 measure)
    (size : ℝ) (hsize : 0 < size) :
    ‖size⁻¹ • weightedMetricValueL2 coefficient hcoefficient coefficientBound hcoefficientNonnegative
        hcoefficientBound weight hweight weightBound hweightBound regularizer forcing
        (size • vector + lift) -
      homogeneousMetricSourceL2 coefficient hcoefficient coefficientBound hcoefficientNonnegative
        hcoefficientBound weight hweight weightBound hweightBound vector‖ ≤
      size⁻¹ * ‖metricSourceErrorMajorant (coefficientBound / Real.sqrt ellipticity)
        weightBound lift regularizer forcing‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [weightedMetricValueL2_coeFn coefficient hcoefficient coefficientBound
    hcoefficientNonnegative hcoefficientBound weight hweight weightBound hweightBound
    regularizer forcing (size • vector + lift),
    homogeneousMetricSourceL2_coeFn coefficient hcoefficient coefficientBound hcoefficientNonnegative
      hcoefficientBound weight hweight weightBound hweightBound vector,
    metricSourceErrorMajorant_coeFn (coefficientBound / Real.sqrt ellipticity)
      weightBound lift regularizer forcing,
    Lp.coeFn_sub (size⁻¹ • weightedMetricValueL2 coefficient hcoefficient coefficientBound
      hcoefficientNonnegative hcoefficientBound weight hweight weightBound hweightBound
      regularizer forcing (size • vector + lift))
      (homogeneousMetricSourceL2 coefficient hcoefficient coefficientBound hcoefficientNonnegative
        hcoefficientBound weight hweight weightBound hweightBound vector),
    Lp.coeFn_smul size⁻¹ (weightedMetricValueL2 coefficient hcoefficient coefficientBound
      hcoefficientNonnegative hcoefficientBound weight hweight weightBound hweightBound
      regularizer forcing (size • vector + lift)),
    Lp.coeFn_add (size • vector) lift, Lp.coeFn_smul size vector,
    hcoefficientBound, hcoercive, hweightBound]
      with point hsource hhomogeneous hmajorant hsub hrescale hadd hscale hnorm hpositive hweightPoint
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hsub hrescale hadd hscale
  rw [hsub, hrescale, hsource, hhomogeneous, hadd, hscale, hmajorant]
  have hconstant : 0 ≤ coefficientBound / Real.sqrt ellipticity :=
    div_nonneg hcoefficientNonnegative (Real.sqrt_nonneg _)
  have hmajorantNonnegative : 0 ≤ weightBound *
      (coefficientBound / Real.sqrt ellipticity * ‖lift point‖ + ‖regularizer point‖) +
        ‖forcing point‖ := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hmajorantNonnegative]
  have herror := weighted_metricValue_normalization_error (coefficient point)
    (vector point) (lift point) (regularizer point) (forcing point) (weight point)
    size ellipticity coefficientBound hsize hellipticity hcoefficientNonnegative hpositive hnorm
  exact herror.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right hweightPoint
      (add_nonneg (mul_nonneg hconstant (norm_nonneg _)) (abs_nonneg _))) le_rfl)
    (inv_nonneg.mpr hsize.le))

theorem weightedMetricValueL2_shifted_homogeneous_error
    (coefficient : X → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : AEStronglyMeasurable coefficient measure)
    (ellipticity coefficientBound : ℝ) (hellipticity : 0 < ellipticity)
    (hcoefficientNonnegative : 0 ≤ coefficientBound)
    (hcoefficientBound : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ coefficientBound)
    (hcoercive : ∀ᵐ point ∂measure, ∀ vector,
      ellipticity * ‖vector‖ ^ 2 ≤ ⟪coefficient point vector, vector⟫)
    (weight : X → ℝ) (hweight : AEStronglyMeasurable weight measure)
    (weightBound : ℝ) (hweightNonnegative : 0 ≤ weightBound)
    (hweightBound : ∀ᵐ point ∂measure, |weight point| ≤ weightBound)
    (regularizer forcing : Lp ℝ 2 measure) (lift vector : Lp SpatialPoint 2 measure) :
    ‖weightedMetricValueL2 coefficient hcoefficient coefficientBound hcoefficientNonnegative
        hcoefficientBound weight hweight weightBound hweightBound regularizer forcing (vector + lift) -
      homogeneousMetricSourceL2 coefficient hcoefficient coefficientBound hcoefficientNonnegative
        hcoefficientBound weight hweight weightBound hweightBound vector‖ ≤
      ‖metricSourceErrorMajorant (coefficientBound / Real.sqrt ellipticity)
        weightBound lift regularizer forcing‖ := by
  simpa only [one_smul, inv_one, one_mul] using
    weightedMetricValueL2_normalization_error coefficient hcoefficient ellipticity coefficientBound
      hellipticity hcoefficientNonnegative hcoefficientBound hcoercive weight hweight weightBound
      hweightNonnegative hweightBound regularizer forcing lift vector 1 (by norm_num)

end JSPPenrose.RegularizedNorm
