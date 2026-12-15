module

public import JSPPenrose.MorreyTraceSmooth
public import JSPPenrose.WeightedH01Trace

/-! The local Morrey trace estimate for the existing H01 space. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set EllipticPdes
open scoped Topology ENNReal RealInnerProductSpace

theorem h01_morrey_trace_with_constants
    (center : EuclideanSpace ℝ (Fin 3)) (radius commonRadius bound beta epsilon : ℝ)
    (hradius : 0 < radius) (hsmall : 2 * radius ≤ commonRadius) (hbound : 0 ≤ bound)
    (hepsilon : 0 < epsilon) (hepsilonSmall : epsilon < 1) (hgap : epsilon < beta) :
    let factor := (2 * radius) ^ (3 : ℕ) / (3 * volume.real (ball center radius))
    let rowBound := ((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) *
      (2 * radius) ^ epsilon) / (1 - (1 / 2 : ℝ) ^ epsilon)
    let columnBound := ((2 : ℝ) ^ (1 + epsilon) * bound *
      (2 * radius) ^ (beta - epsilon)) / (1 - (1 / 2 : ℝ) ^ (beta - epsilon))
    let gradientConstant := 2 * factor ^ (2 : ℕ) * rowBound * columnBound
    let valueConstant := 2 * (bound * radius ^ (1 + beta) / volume.real (ball center radius))
    0 ≤ gradientConstant ∧ 0 ≤ valueConstant ∧
      ∀ (measure : Measure (EuclideanSpace ℝ (Fin 3))) [SFinite measure],
        measure ≪ volume →
        (∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
          measure (closedBall point size) ≤ ENNReal.ofReal (bound * size ^ (1 + beta))) →
        ∀ function : H1Graph.H01 volume (ball center radius),
          (∫⁻ point in ball center radius,
            ENNReal.ofReal (H1Graph.fnL function.val point ^ (2 : ℕ)) ∂measure) ≤
              ENNReal.ofReal (gradientConstant * ‖H1Graph.gradL function.val‖ ^ (2 : ℕ) +
                valueConstant * ‖H1Graph.fnL function.val‖ ^ (2 : ℕ)) := by
  let factor := (2 * radius) ^ (3 : ℕ) / (3 * volume.real (ball center radius))
  let rowBound := ((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) *
    (2 * radius) ^ epsilon) / (1 - (1 / 2 : ℝ) ^ epsilon)
  let columnBound := ((2 : ℝ) ^ (1 + epsilon) * bound *
    (2 * radius) ^ (beta - epsilon)) / (1 - (1 / 2 : ℝ) ^ (beta - epsilon))
  let gradientConstant := 2 * factor ^ (2 : ℕ) * rowBound * columnBound
  let valueConstant := 2 * (bound * radius ^ (1 + beta) / volume.real (ball center radius))
  have hrowPositive : 0 ≤ rowBound := by
    dsimp only [rowBound]
    have hratio := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hepsilon
    positivity
  have hcolumnPositive : 0 ≤ columnBound := by
    dsimp only [columnBound]
    have hratio := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (sub_pos.mpr hgap)
    positivity
  have hgradientConstant : 0 ≤ gradientConstant := by dsimp only [gradientConstant]; positivity
  have hvalueConstant : 0 ≤ valueConstant := by dsimp only [valueConstant]; positivity
  refine ⟨hgradientConstant, hvalueConstant, ?_⟩
  intro measure hfinite habsolutelyContinuous hmorrey function
  apply h01_trace_bound_of_smooth_bound (measure.restrict (ball center radius))
    (habsolutelyContinuous.restrict _) gradientConstant valueConstant
    (function := function)
  intro test
  have htrace := smooth_l2_morrey_trace measure center radius commonRadius bound beta epsilon
    hradius hsmall hbound hepsilon hepsilonSmall hgap hmorrey test test.property.1
  have hvalue : (∫ point in ball center radius, (test : EuclideanSpace ℝ (Fin 3) → ℝ) point ^ (2 : ℕ)) =
      ‖H1Graph.fnL (H1Graph.testGraphₗ volume (ball center radius) test)‖ ^ (2 : ℕ) := by
    rw [H1Graph.fnL_testGraphₗ,
      ← real_inner_self_eq_norm_sq (H1Graph.fnCls volume (ball center radius) test), H1Graph.fnCls,
      H1Graph.inner_toLp_toLp]
    apply integral_congr_ae
    exact Eventually.of_forall fun point => by simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hgradient : (∫ point in ball center radius, ‖fderiv ℝ (test : _ → ℝ) point‖ ^ (2 : ℕ)) =
      ‖H1Graph.gradL (H1Graph.testGraphₗ volume (ball center radius) test)‖ ^ (2 : ℕ) := by
    rw [H1Graph.gradL_testGraphₗ,
      ← real_inner_self_eq_norm_sq (H1Graph.gradCls volume (ball center radius) test), H1Graph.gradCls,
      H1Graph.inner_toLp_toLp]
    apply integral_congr_ae
    exact Eventually.of_forall fun point => by
      dsimp only
      rw [real_inner_self_eq_norm_sq]
      change ‖fderiv ℝ (test : _ → ℝ) point‖ ^ (2 : ℕ) =
        ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
          (fderiv ℝ (test : _ → ℝ) point)‖ ^ (2 : ℕ)
      rw [LinearIsometryEquiv.norm_map]
  have hvalueExtended : (∫⁻ point in ball center radius, ENNReal.ofReal ((test : EuclideanSpace ℝ (Fin 3) → ℝ) point ^ (2 : ℕ))) =
      ENNReal.ofReal (‖H1Graph.fnL (H1Graph.testGraphₗ volume (ball center radius) test)‖ ^ (2 : ℕ)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((memLp_of_mem test.property).integrable_sq) (Eventually.of_forall fun point => sq_nonneg _), hvalue]
  have hderivativeMem : MemLp (fderiv ℝ (test : _ → ℝ)) 2 (volume.restrict (ball center radius)) :=
    (test.property.1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (test.property.2.1.fderiv ℝ)
  have hgradientExtended : (∫⁻ point in ball center radius,
      ENNReal.ofReal (‖fderiv ℝ (test : _ → ℝ) point‖ ^ (2 : ℕ))) =
      ENNReal.ofReal (‖H1Graph.gradL (H1Graph.testGraphₗ volume (ball center radius) test)‖ ^ (2 : ℕ)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hderivativeMem.integrable_norm_pow (by norm_num))
      (Eventually.of_forall fun point => sq_nonneg _), hgradient]
  rw [hvalueExtended, hgradientExtended] at htrace
  have hcoefficient :
      2 * ENNReal.ofReal (factor ^ (2 : ℕ)) *
          (ENNReal.ofReal rowBound * ENNReal.ofReal columnBound) =
        ENNReal.ofReal gradientConstant := by
    dsimp only [gradientConstant]
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hrowPositive),
      ENNReal.ofReal_mul (mul_nonneg (by norm_num) (sq_nonneg _)),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    ac_rfl
  have hcoeffValue : 2 * ENNReal.ofReal
      (bound * radius ^ (1 + beta) / volume.real (ball center radius)) = ENNReal.ofReal valueConstant := by
    dsimp only [valueConstant]
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  change (∫⁻ point in ball center radius, ENNReal.ofReal ((test : EuclideanSpace ℝ (Fin 3) → ℝ) point ^ (2 : ℕ)) ∂measure) ≤ _
  have htrace2 : (∫⁻ point in ball center radius, ENNReal.ofReal ((test : EuclideanSpace ℝ (Fin 3) → ℝ) point ^ (2 : ℕ)) ∂measure) ≤
    (2 * ENNReal.ofReal (factor ^ (2 : ℕ)) * (ENNReal.ofReal rowBound * ENNReal.ofReal columnBound)) *
      ENNReal.ofReal (‖H1Graph.gradL (H1Graph.testGraphₗ volume (ball center radius) test)‖ ^ (2 : ℕ)) +
    (2 * ENNReal.ofReal (bound * radius ^ (1 + beta) / volume.real (ball center radius))) *
      ENNReal.ofReal (‖H1Graph.fnL (H1Graph.testGraphₗ volume (ball center radius) test)‖ ^ (2 : ℕ)) := by simpa only [factor,rowBound,columnBound,mul_assoc] using htrace
  rw [hcoefficient, hcoeffValue, ← ENNReal.ofReal_mul hgradientConstant,
    ← ENNReal.ofReal_mul hvalueConstant, ← ENNReal.ofReal_add (by positivity) (by positivity)] at htrace2
  exact htrace2

theorem exists_h01_morrey_trace_constants
    (center : EuclideanSpace ℝ (Fin 3)) (radius commonRadius bound beta epsilon : ℝ)
    (hradius : 0 < radius) (hsmall : 2 * radius ≤ commonRadius) (hbound : 0 ≤ bound)
    (hepsilon : 0 < epsilon) (hepsilonSmall : epsilon < 1) (hgap : epsilon < beta) :
    ∃ gradientConstant ≥ 0, ∃ valueConstant ≥ 0,
      ∀ (measure : Measure (EuclideanSpace ℝ (Fin 3))) [SFinite measure],
        measure ≪ volume →
        (∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
          measure (closedBall point size) ≤ ENNReal.ofReal (bound * size ^ (1 + beta))) →
        ∀ function : H1Graph.H01 volume (ball center radius),
          (∫⁻ point in ball center radius,
            ENNReal.ofReal (H1Graph.fnL function.val point ^ (2 : ℕ)) ∂measure) ≤
              ENNReal.ofReal (gradientConstant * ‖H1Graph.gradL function.val‖ ^ (2 : ℕ) +
                valueConstant * ‖H1Graph.fnL function.val‖ ^ (2 : ℕ)) := by
  let factor := (2 * radius) ^ (3 : ℕ) / (3 * volume.real (ball center radius))
  let rowBound := ((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) *
    (2 * radius) ^ epsilon) / (1 - (1 / 2 : ℝ) ^ epsilon)
  let columnBound := ((2 : ℝ) ^ (1 + epsilon) * bound *
    (2 * radius) ^ (beta - epsilon)) / (1 - (1 / 2 : ℝ) ^ (beta - epsilon))
  let gradientConstant := 2 * factor ^ (2 : ℕ) * rowBound * columnBound
  let valueConstant := 2 * (bound * radius ^ (1 + beta) / volume.real (ball center radius))
  have h := h01_morrey_trace_with_constants center radius commonRadius bound beta epsilon
    hradius hsmall hbound hepsilon hepsilonSmall hgap
  exact ⟨gradientConstant, h.1, valueConstant, h.2.1, h.2.2⟩

end

end JSPPenrose
