module

public import JSPPenrose.CoordinateRegularizedNormDerivative
public import JSPPenrose.RegularizedSourceL2Map

/-!
The actual positive quadratic form defines a continuous L2 source map.
The estimates retain the inverse-metric coefficient itself. They require
neither a measurable matrix square root nor an orthonormal frame field.

The regularizer is nonzero almost everywhere. Its lower bound is absent
from the Lipschitz constant, which depends on ellipticity and the upper
operator bound only.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal RealInnerProductSpace

namespace JSPPenrose.RegularizedNorm

theorem metricValue_le_operator_bound
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint)
    (vector : SpatialPoint) (regularizer bound : ℝ)
    (hbound : 0 ≤ bound) (hcoefficient : ‖coefficient‖ ≤ bound) :
    metricValue coefficient vector regularizer ≤ Real.sqrt bound * ‖vector‖ + |regularizer| := by
  have hinner : ⟪coefficient vector, vector⟫ ≤ bound * ‖vector‖ ^ 2 := by
    have h := (real_inner_le_norm (coefficient vector) vector).trans
      (mul_le_mul_of_nonneg_right (coefficient.le_opNorm vector) (norm_nonneg vector))
    calc
      ⟪coefficient vector, vector⟫ ≤ ‖coefficient‖ * ‖vector‖ * ‖vector‖ := h
      _ = ‖coefficient‖ * ‖vector‖ ^ 2 := by ring
      _ ≤ bound * ‖vector‖ ^ 2 := mul_le_mul_of_nonneg_right hcoefficient (sq_nonneg _)
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (abs_nonneg _), ?_⟩
  have hsqrt : Real.sqrt bound ^ 2 = bound := Real.sq_sqrt hbound
  have habs : |regularizer| ^ 2 = regularizer ^ 2 := sq_abs regularizer
  nlinarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg bound) (norm_nonneg vector))
    (abs_nonneg regularizer)]

theorem metricValue_lipschitzWith_of_nonzero
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint)
    (regularizer ellipticity bound : ℝ)
    (hregularizer : regularizer ≠ 0) (hellipticity : 0 < ellipticity)
    (hbound : 0 ≤ bound)
    (hcoercive : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ ⟪coefficient vector, vector⟫)
    (hcoefficient : ‖coefficient‖ ≤ bound) :
    LipschitzWith (Real.toNNReal (bound / Real.sqrt ellipticity))
      (fun vector => metricValue coefficient vector regularizer) := by
  have hconstant : 0 ≤ bound / Real.sqrt ellipticity := div_nonneg hbound (Real.sqrt_nonneg _)
  have hdifferentiable (point : SpatialPoint) :
      DifferentiableAt ℝ (fun vector => metricValue coefficient vector regularizer) point :=
    (hasFDerivAt_metricValue (hasFDerivAt_const coefficient point) (hasFDerivAt_id point)
      (hasFDerivAt_const regularizer point) ellipticity hellipticity (hcoercive point)
      (Or.inr hregularizer)).differentiableAt
  have hderivative (point : SpatialPoint) :
      ‖fderiv ℝ (fun vector => metricValue coefficient vector regularizer) point‖ ≤
        bound / Real.sqrt ellipticity := by
    have h := norm_derivative_metricValue_le_of_nonzero
      (hasFDerivAt_const coefficient point) (hasFDerivAt_id point)
      (hasFDerivAt_const regularizer point) (hdifferentiable point).hasFDerivAt
      ellipticity bound 0 hellipticity hbound le_rfl (hcoercive point) hcoefficient
      (by
        change ‖(0 : SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint)‖ ≤ 0
        exact (norm_zero (E := SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint)).le) (Or.inr hregularizer)
    simp only [norm_zero, zero_div, zero_mul, add_zero] at h
    exact h.trans ((mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := SpatialPoint)) hconstant).trans_eq
      (mul_one _))
  apply LipschitzWith.of_dist_le_mul
  intro first second
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hconstant]
  exact (convex_univ : Convex ℝ (Set.univ : Set SpatialPoint)).norm_image_sub_le_of_norm_fderiv_le
    (fun point _ => hdifferentiable point) (fun point _ => hderivative point)
    (mem_univ second) (mem_univ first)

variable {X : Type*} [MeasurableSpace X] {measure : Measure X}

theorem metricValue_memLp_two
    (coefficient : X → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : AEStronglyMeasurable coefficient measure)
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hcoefficientBound : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ bound)
    {vector : X → SpatialPoint} {regularizer : X → ℝ}
    (hvector : MemLp vector 2 measure) (hregularizer : MemLp regularizer 2 measure) :
    MemLp (fun point => metricValue (coefficient point) (vector point) (regularizer point))
      2 measure := by
  have hcontinuous : Continuous
      (fun value : (SpatialPoint →L[ℝ] SpatialPoint) × SpatialPoint × ℝ =>
        metricValue value.1 value.2.1 value.2.2) := by
    unfold metricValue
    fun_prop
  have htuple : AEStronglyMeasurable
      (fun point => (coefficient point, (vector point, regularizer point))) measure :=
    hcoefficient.prodMk (hvector.aestronglyMeasurable.prodMk hregularizer.aestronglyMeasurable)
  have hmeasurable : AEStronglyMeasurable
      (fun point => metricValue (coefficient point) (vector point) (regularizer point)) measure := by
    exact hcontinuous.comp_aestronglyMeasurable
      (f := fun point => (coefficient point, (vector point, regularizer point))) htuple
  have hmajorant := (hvector.norm.const_mul (Real.sqrt bound)).add hregularizer.norm
  apply hmajorant.mono' hmeasurable
  filter_upwards [hcoefficientBound] with point hpoint
  simp only [Pi.add_apply]
  change |metricValue (coefficient point) (vector point) (regularizer point)| ≤
    Real.sqrt bound * ‖vector point‖ + |regularizer point|
  have hnonnegative : 0 ≤ metricValue (coefficient point) (vector point) (regularizer point) :=
    Real.sqrt_nonneg _
  rw [abs_of_nonneg hnonnegative]
  exact metricValue_le_operator_bound (coefficient point) (vector point) (regularizer point)
    bound hbound hpoint

theorem weighted_metricValue_memLp_two
    (coefficient : X → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : AEStronglyMeasurable coefficient measure)
    (coefficientBound : ℝ) (hcoefficientNonnegative : 0 ≤ coefficientBound)
    (hcoefficientBound : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ coefficientBound)
    (weight : X → ℝ) (hweight : AEStronglyMeasurable weight measure)
    (weightBound : ℝ) (hweightBound : ∀ᵐ point ∂measure, |weight point| ≤ weightBound)
    {vector : X → SpatialPoint} {regularizer forcing : X → ℝ}
    (hvector : MemLp vector 2 measure) (hregularizer : MemLp regularizer 2 measure)
    (hforcing : MemLp forcing 2 measure) :
    MemLp (fun point => weight point * metricValue (coefficient point) (vector point)
      (regularizer point) + forcing point) 2 measure := by
  have hvalue := metricValue_memLp_two coefficient hcoefficient coefficientBound
    hcoefficientNonnegative hcoefficientBound hvector hregularizer
  have hweighted : MemLp (fun point => weight point *
      metricValue (coefficient point) (vector point) (regularizer point)) 2 measure := by
    apply hvalue.of_le_mul (c := weightBound) (hweight.mul hvalue.aestronglyMeasurable)
    filter_upwards [hweightBound] with point hpoint
    simp only [Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hpoint (abs_nonneg _)
  apply (hweighted.add hforcing).ae_eq
  exact Eventually.of_forall fun point => Pi.add_apply _ _ point

def weightedMetricValueL2
    (coefficient : X → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : AEStronglyMeasurable coefficient measure)
    (coefficientBound : ℝ) (hcoefficientNonnegative : 0 ≤ coefficientBound)
    (hcoefficientBound : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ coefficientBound)
    (weight : X → ℝ) (hweight : AEStronglyMeasurable weight measure)
    (weightBound : ℝ) (hweightBound : ∀ᵐ point ∂measure, |weight point| ≤ weightBound)
    (regularizer forcing : Lp ℝ 2 measure) (vector : Lp SpatialPoint 2 measure) : Lp ℝ 2 measure :=
  (weighted_metricValue_memLp_two coefficient hcoefficient coefficientBound hcoefficientNonnegative
    hcoefficientBound weight hweight weightBound hweightBound (Lp.memLp vector)
    (Lp.memLp regularizer) (Lp.memLp forcing)).toLp
      (fun point => weight point * metricValue (coefficient point) (vector point)
        (regularizer point) + forcing point)

theorem weightedMetricValueL2_coeFn
    (coefficient : X → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : AEStronglyMeasurable coefficient measure)
    (coefficientBound : ℝ) (hcoefficientNonnegative : 0 ≤ coefficientBound)
    (hcoefficientBound : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ coefficientBound)
    (weight : X → ℝ) (hweight : AEStronglyMeasurable weight measure)
    (weightBound : ℝ) (hweightBound : ∀ᵐ point ∂measure, |weight point| ≤ weightBound)
    (regularizer forcing : Lp ℝ 2 measure) (vector : Lp SpatialPoint 2 measure) :
    weightedMetricValueL2 coefficient hcoefficient coefficientBound hcoefficientNonnegative
      hcoefficientBound weight hweight weightBound hweightBound regularizer forcing vector =ᵐ[measure]
      fun point => weight point * metricValue (coefficient point) (vector point)
        (regularizer point) + forcing point :=
  MemLp.coeFn_toLp _

theorem weightedMetricValueL2_lipschitzWith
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
    (regularizer forcing : Lp ℝ 2 measure)
    (hregularizer : ∀ᵐ point ∂measure, regularizer point ≠ 0) :
    LipschitzWith (Real.toNNReal (weightBound * (coefficientBound / Real.sqrt ellipticity)))
      (weightedMetricValueL2 coefficient hcoefficient coefficientBound hcoefficientNonnegative
        hcoefficientBound weight hweight weightBound hweightBound regularizer forcing) := by
  have hconstant : 0 ≤ weightBound * (coefficientBound / Real.sqrt ellipticity) :=
    mul_nonneg hweightNonnegative (div_nonneg hcoefficientNonnegative (Real.sqrt_nonneg _))
  apply LipschitzWith.of_dist_le_mul
  intro first second
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hconstant]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [weightedMetricValueL2_coeFn coefficient hcoefficient coefficientBound
    hcoefficientNonnegative hcoefficientBound weight hweight weightBound hweightBound regularizer forcing first,
    weightedMetricValueL2_coeFn coefficient hcoefficient coefficientBound
      hcoefficientNonnegative hcoefficientBound weight hweight weightBound hweightBound regularizer forcing second,
    Lp.coeFn_sub (weightedMetricValueL2 coefficient hcoefficient coefficientBound hcoefficientNonnegative
      hcoefficientBound weight hweight weightBound hweightBound regularizer forcing first)
      (weightedMetricValueL2 coefficient hcoefficient coefficientBound hcoefficientNonnegative
        hcoefficientBound weight hweight weightBound hweightBound regularizer forcing second),
    Lp.coeFn_sub first second, hcoefficientBound, hcoercive, hweightBound, hregularizer]
    with point hfirst hsecond hdifference hvectors hnorm hpositive hweightPoint hregularizerPoint
  simp only [Pi.sub_apply] at hdifference hvectors
  rw [hdifference, hfirst, hsecond, hvectors, Real.norm_eq_abs]
  have hmetric := (metricValue_lipschitzWith_of_nonzero (coefficient point) (regularizer point)
    ellipticity coefficientBound hregularizerPoint hellipticity hcoefficientNonnegative hpositive hnorm).dist_le_mul
      (first point) (second point)
  rw [Real.dist_eq, dist_eq_norm,
    Real.coe_toNNReal _ (div_nonneg hcoefficientNonnegative (Real.sqrt_nonneg _))] at hmetric
  have hfactor : weight point * metricValue (coefficient point) (first point) (regularizer point) +
      forcing point - (weight point * metricValue (coefficient point) (second point) (regularizer point) +
        forcing point) = weight point *
          (metricValue (coefficient point) (first point) (regularizer point) -
            metricValue (coefficient point) (second point) (regularizer point)) := by ring
  rw [hfactor, abs_mul]
  exact (mul_le_mul hweightPoint hmetric (abs_nonneg _)
    hweightNonnegative).trans_eq (by ring)

end JSPPenrose.RegularizedNorm
