module

public import JSPPenrose.MorreyH01Trace
public import JSPPenrose.MorreyTraceCoefficientScale
public import JSPPenrose.H01BallPoincare

/-! A common small form bound from the actual local Morrey mass estimate. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set EllipticPdes
open scoped Topology ENNReal RealInnerProductSpace

theorem h01_morrey_form_bound
    (center : EuclideanSpace ℝ (Fin 3)) (radius commonRadius bound beta epsilon : ℝ)
    (hradius : 0 < radius) (hsmall : 2 * radius ≤ commonRadius) (hbound : 0 ≤ bound)
    (hepsilon : 0 < epsilon) (hepsilonSmall : epsilon < 1) (hgap : epsilon < beta)
    (measure : Measure (EuclideanSpace ℝ (Fin 3))) [SFinite measure]
    (habsolutelyContinuous : measure ≪ volume)
    (hmorrey : ∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
      measure (closedBall point size) ≤ ENNReal.ofReal (bound * size ^ (1 + beta)))
    (function : H1Graph.H01 volume (ball center radius)) :
    (∫⁻ point in ball center radius, ENNReal.ofReal (H1Graph.fnL function.val point ^ (2 : ℕ)) ∂measure) ≤
      ENNReal.ofReal (((2048 * (2 : ℝ) ^ beta /
        (9 * (Real.pi * 4 / 3) * (1 - (1 / 2 : ℝ) ^ epsilon) *
          (1 - (1 / 2 : ℝ) ^ (beta - epsilon)))) + 4 / (Real.pi * 4 / 3)) *
        bound * radius ^ beta * ‖H1Graph.gradL function.val‖ ^ (2 : ℕ)) := by
  have htrace := h01_morrey_trace_with_constants center radius commonRadius bound beta epsilon
    hradius hsmall hbound hepsilon hepsilonSmall hgap
  obtain ⟨hgradientConstant, hvalueConstant, hboundTrace⟩ := htrace
  have hactual := hboundTrace measure habsolutelyContinuous hmorrey function
  have hscale := morrey_trace_coefficient_scale center radius bound beta epsilon hradius hepsilon hgap
  have hpoincare := h01_ball_poincare center radius function
  let gradientCoefficient := 2048 * (2 : ℝ) ^ beta /
    (9 * (Real.pi * 4 / 3) * (1 - (1 / 2 : ℝ) ^ epsilon) *
      (1 - (1 / 2 : ℝ) ^ (beta - epsilon)))
  let lowerCoefficient := 4 / (Real.pi * 4 / 3)
  have hgradientScale := congrArg
    (fun coefficient : ℝ => coefficient * ‖H1Graph.gradL function.val‖ ^ (2 : ℕ)) hscale.1
  have hlowerScale := congrArg
    (fun coefficient : ℝ => coefficient * ‖H1Graph.gradL function.val‖ ^ (2 : ℕ)) hscale.2
  have hcoefficient :
      (2 * (((2 * radius) ^ (3 : ℕ) / (3 * volume.real (ball center radius))) ^ (2 : ℕ)) *
        (((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) * (2 * radius) ^ epsilon) /
          (1 - (1 / 2 : ℝ) ^ epsilon)) *
        (((2 : ℝ) ^ (1 + epsilon) * bound * (2 * radius) ^ (beta - epsilon)) /
          (1 - (1 / 2 : ℝ) ^ (beta - epsilon)))) *
          ‖H1Graph.gradL function.val‖ ^ (2 : ℕ) +
        (2 * (bound * radius ^ (1 + beta) / volume.real (ball center radius))) *
          (2 * radius ^ (2 : ℕ) * ‖H1Graph.gradL function.val‖ ^ (2 : ℕ)) =
      (gradientCoefficient + lowerCoefficient) * bound * radius ^ beta *
        ‖H1Graph.gradL function.val‖ ^ (2 : ℕ) := by
    dsimp only [gradientCoefficient, lowerCoefficient]
    calc
      _ = _ := congrArg₂ (fun first second : ℝ => first + second) hgradientScale
        (by simpa only [mul_assoc] using hlowerScale)
      _ = _ := by ring
  apply hactual.trans
  apply ENNReal.ofReal_le_ofReal
  have hvalueBound := mul_le_mul_of_nonneg_left hpoincare hvalueConstant
  calc
    _ ≤ _ + (2 * (bound * radius ^ (1 + beta) / volume.real (ball center radius))) *
        (2 * radius ^ (2 : ℕ) * ‖H1Graph.gradL function.val‖ ^ (2 : ℕ)) :=
      add_le_add le_rfl hvalueBound
    _ = _ := hcoefficient

theorem exists_common_small_morrey_form_radius
    (commonRadius bound beta error : ℝ) (hcommonRadius : 0 < commonRadius)
    (hbound : 0 ≤ bound) (hbeta : 0 < beta) (herror : 0 < error) :
    ∃ radius > 0, 2 * radius ≤ commonRadius ∧
      ∀ (measure : Measure (EuclideanSpace ℝ (Fin 3))) [SFinite measure],
        measure ≪ volume →
        ∀ center : EuclideanSpace ℝ (Fin 3),
        (∀ point ∈ ball center radius,
          ∀ size : ℝ, 0 < size → size ≤ commonRadius →
            measure (closedBall point size) ≤ ENNReal.ofReal (bound * size ^ (1 + beta))) →
        ∀ function : H1Graph.H01 volume (ball center radius),
          (∫⁻ point in ball center radius,
            ENNReal.ofReal (H1Graph.fnL function.val point ^ (2 : ℕ)) ∂measure) ≤
              ENNReal.ofReal (error * ‖H1Graph.gradL function.val‖ ^ (2 : ℕ)) := by
  let epsilon := min (beta / 2) (1 / 2)
  have hepsilon : 0 < epsilon := lt_min (by linarith) (by norm_num)
  have hepsilonSmall : epsilon < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hgap : epsilon < beta := (min_le_left _ _).trans_lt (by linarith)
  let coefficient := (2048 * (2 : ℝ) ^ beta /
    (9 * (Real.pi * 4 / 3) * (1 - (1 / 2 : ℝ) ^ epsilon) *
      (1 - (1 / 2 : ℝ) ^ (beta - epsilon)))) + 4 / (Real.pi * 4 / 3)
  let radii := fun index : ℕ => (commonRadius / 2) * (1 / 2 : ℝ) ^ index
  have hradii : Tendsto radii atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (commonRadius / 2)
  have hsmallness : Tendsto (fun index => coefficient * bound * (radii index) ^ beta) atTop (𝓝 0) := by
    have h := (((Real.continuousAt_rpow_const 0 beta (Or.inr hbeta.le)).tendsto.comp
      hradii).const_mul (coefficient * bound))
    simpa only [Function.comp_apply,Real.zero_rpow hbeta.ne', mul_zero] using h
  obtain ⟨index, hindex⟩ := ((tendsto_order.mp hsmallness).2 error herror).exists
  have hradius : 0 < radii index := by dsimp only [radii]; positivity
  have hsmall : 2 * radii index ≤ commonRadius := by
    have hpower := pow_le_one₀ (n := index) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have h := mul_le_mul_of_nonneg_left hpower (le_of_lt (half_pos hcommonRadius))
    dsimp only [radii]
    linarith
  refine ⟨radii index, hradius, hsmall, ?_⟩
  intro measure hfinite habsolutelyContinuous center hmorrey function
  have h := h01_morrey_form_bound center (radii index) commonRadius bound beta epsilon hradius hsmall
    hbound hepsilon hepsilonSmall hgap measure habsolutelyContinuous hmorrey function
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right hindex.le (sq_nonneg _)

end

end JSPPenrose
