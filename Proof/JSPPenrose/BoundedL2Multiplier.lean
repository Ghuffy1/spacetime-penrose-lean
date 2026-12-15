module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Operator.Mul

/-! Bounded measurable operator fields and scalar weights act on the actual L² classes. -/

@[expose] public section

namespace JSPPenrose.BoundedL2Multiplier

noncomputable section

open Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {X V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {measure : Measure X}

def field (coefficient : X → V →L[ℝ] V)
    (hmeasurable : AEStronglyMeasurable coefficient measure)
    (bound : ℝ) (hbound : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ bound) :
    Lp V 2 measure →L[ℝ] Lp V 2 measure :=
  (ContinuousLinearMap.id ℝ (V →L[ℝ] V)).holderL measure ⊤ 2 2
    ((memLp_top_of_bound hmeasurable bound hbound).toLp coefficient)

theorem field_ae (coefficient : X → V →L[ℝ] V)
    (hmeasurable : AEStronglyMeasurable coefficient measure)
    (bound : ℝ) (hbound : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ bound)
    (function : Lp V 2 measure) :
    field coefficient hmeasurable bound hbound function =ᵐ[measure]
      fun point => coefficient point (function point) := by
  have hlift := (memLp_top_of_bound hmeasurable bound hbound).coeFn_toLp
  have hproduct := (ContinuousLinearMap.id ℝ (V →L[ℝ] V)).coeFn_holder (r := 2)
    ((memLp_top_of_bound hmeasurable bound hbound).toLp coefficient) function
  filter_upwards [hproduct, hlift] with point hproductPoint hliftPoint
  simpa only [field, ContinuousLinearMap.holderL_apply_apply, hliftPoint, ContinuousLinearMap.id_apply] using hproductPoint

theorem field_norm_le (coefficient : X → V →L[ℝ] V)
    (hmeasurable : AEStronglyMeasurable coefficient measure)
    (bound : ℝ) (hbound : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ bound)
    (function : Lp V 2 measure) :
    ‖field coefficient hmeasurable bound hbound function‖ ≤ bound * ‖function‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [field_ae coefficient hmeasurable bound hbound function, hbound]
    with point hvalue hcoefficient
  rw [hvalue]
  exact ((coefficient point).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hcoefficient (norm_nonneg _))

def scalar (weight : X → ℝ) (hmeasurable : AEStronglyMeasurable weight measure)
    (bound : ℝ) (hbound : ∀ᵐ point ∂measure, ‖weight point‖ ≤ bound) :
    Lp ℝ 2 measure →L[ℝ] Lp ℝ 2 measure :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holderL measure ⊤ 2 2
    ((memLp_top_of_bound hmeasurable bound hbound).toLp weight)

theorem scalar_ae (weight : X → ℝ) (hmeasurable : AEStronglyMeasurable weight measure)
    (bound : ℝ) (hbound : ∀ᵐ point ∂measure, ‖weight point‖ ≤ bound)
    (function : Lp ℝ 2 measure) :
    scalar weight hmeasurable bound hbound function =ᵐ[measure]
      fun point => weight point * function point := by
  have hlift := (memLp_top_of_bound hmeasurable bound hbound).coeFn_toLp
  have hproduct := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).coeFn_holder (r := 2)
    ((memLp_top_of_bound hmeasurable bound hbound).toLp weight) function
  filter_upwards [hproduct, hlift] with point hproductPoint hliftPoint
  simpa only [scalar, ContinuousLinearMap.holderL_apply_apply, hliftPoint, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    using hproductPoint

private theorem norm_sq_integral (function : Lp V 2 measure) :
    ‖function‖ ^ 2 = ∫ point, ‖function point‖ ^ 2 ∂measure := by
  calc
    _ = inner ℝ function function := (real_inner_self_eq_norm_sq function).symm
    _ = ∫ point, inner ℝ (function point) (function point) ∂measure := L2.inner_def _ _
    _ = _ := by simp only [real_inner_self_eq_norm_sq]

theorem norm_sq_lower_of_ae (source target : Lp V 2 measure) (lower : ℝ)
    (hlower : ∀ᵐ point ∂measure, lower * ‖source point‖ ^ 2 ≤ ‖target point‖ ^ 2) :
    lower * ‖source‖ ^ 2 ≤ ‖target‖ ^ 2 := by
  have hsource : Integrable (fun point => ‖source point‖ ^ 2) measure :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable source)).mp (Lp.memLp source)
  have htarget : Integrable (fun point => ‖target point‖ ^ 2) measure :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable target)).mp (Lp.memLp target)
  calc
    _ = ∫ point, lower * ‖source point‖ ^ 2 ∂measure := by
      rw [norm_sq_integral, integral_const_mul]
    _ ≤ ∫ point, ‖target point‖ ^ 2 ∂measure :=
      integral_mono_ae (hsource.const_mul lower) htarget hlower
    _ = _ := (norm_sq_integral target).symm

theorem field_norm_sq_lower (coefficient : X → V →L[ℝ] V)
    (hmeasurable : AEStronglyMeasurable coefficient measure)
    (bound : ℝ) (hbound : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ bound)
    (lower : ℝ)
    (hlower : ∀ᵐ point ∂measure, ∀ vector : V,
      lower * ‖vector‖ ^ 2 ≤ ‖coefficient point vector‖ ^ 2)
    (function : Lp V 2 measure) :
    lower * ‖function‖ ^ 2 ≤ ‖field coefficient hmeasurable bound hbound function‖ ^ 2 := by
  apply norm_sq_lower_of_ae
  filter_upwards [field_ae coefficient hmeasurable bound hbound function, hlower]
    with point hvalue hpoint
  rw [hvalue]
  exact hpoint (function point)

theorem scalar_norm_sq_lower (weight : X → ℝ)
    (hmeasurable : AEStronglyMeasurable weight measure)
    (bound : ℝ) (hbound : ∀ᵐ point ∂measure, ‖weight point‖ ≤ bound)
    (lower : ℝ) (hlower : ∀ᵐ point ∂measure, lower ≤ weight point ^ 2)
    (function : Lp ℝ 2 measure) :
    lower * ‖function‖ ^ 2 ≤ ‖scalar weight hmeasurable bound hbound function‖ ^ 2 := by
  apply norm_sq_lower_of_ae
  filter_upwards [scalar_ae weight hmeasurable bound hbound function, hlower]
    with point hvalue hpoint
  simpa only [hvalue, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs] using
    (mul_le_mul_of_nonneg_right hpoint (sq_nonneg (function point)))

end

end JSPPenrose.BoundedL2Multiplier
