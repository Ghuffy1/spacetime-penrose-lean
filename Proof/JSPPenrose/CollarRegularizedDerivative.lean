module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.Compact

/-!
Uniform smallness of the regularized decreasing collar derivative. The compact
argument uses continuity and vanishing of the numerator on the zero set of the
nonnegative denominator. Endpoint zero collars supply that vanishing for a
function nonnegative on a closed interval.
-/

@[expose] public section

namespace JSPPenrose.CollarConstraint

noncomputable section

open Filter Set
open scoped Topology

theorem exists_uniform_small_regularized_ratio
    {X : Type*} [TopologicalSpace X] {region : Set X} (hcompact : IsCompact region)
    (denominator numerator : X → ℝ) (hdenominator : Continuous denominator)
    (hnumerator : Continuous numerator) (hnonnegative : ∀ point ∈ region, 0 ≤ denominator point)
    (hzero : ∀ point ∈ region, denominator point = 0 → numerator point = 0)
    (error : ℝ) (herror : 0 < error) :
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ parameter : ℝ,
      0 < parameter → parameter < threshold → ∀ point ∈ region,
        |parameter * numerator point / (denominator point + parameter)| < error := by
  obtain ⟨bound, hbound⟩ := hcompact.bddAbove_image hnumerator.abs.continuousOn
  let boundPositive := |bound| + 1
  have hboundPositive : 0 < boundPositive := by
    dsimp only [boundPositive]
    linarith only [abs_nonneg bound]
  have hboundPoint (point : X) (hpoint : point ∈ region) : |numerator point| ≤ boundPositive := by
    have h := hbound (mem_image_of_mem (fun other => |numerator other|) hpoint)
    dsimp only [boundPositive]
    linarith only [h, le_abs_self bound]
  let largeNumerator := region ∩ {point | error / 2 ≤ |numerator point|}
  have hlargeCompact : IsCompact largeNumerator :=
    hcompact.inter_right (isClosed_le continuous_const hnumerator.abs)
  have hpositive (point : X) (hpoint : point ∈ largeNumerator) : 0 < denominator point := by
    have hnonnegativePoint := hnonnegative point hpoint.1
    by_contra hnotpositive
    have hdenominatorZero : denominator point = 0 :=
      le_antisymm (le_of_not_gt hnotpositive) hnonnegativePoint
    have hnumeratorZero := hzero point hpoint.1 hdenominatorZero
    have hlarge : error / 2 ≤ |numerator point| := hpoint.2
    rw [hnumeratorZero, abs_zero] at hlarge
    linarith only [hlarge, herror]
  obtain ⟨lower, hlower, hlowerBound⟩ :=
    hlargeCompact.exists_forall_le' hdenominator.continuousOn hpositive
  let threshold := error * lower / (2 * boundPositive)
  have hthreshold : 0 < threshold :=
    div_pos (mul_pos herror hlower) (mul_pos (by norm_num) hboundPositive)
  refine ⟨threshold, hthreshold, ?_⟩
  intro parameter hparameter hsmall point hpoint
  have hdenominatorPoint := hnonnegative point hpoint
  have hsum : 0 < denominator point + parameter :=
    add_pos_of_nonneg_of_pos hdenominatorPoint hparameter
  have habsolute : |parameter * numerator point / (denominator point + parameter)| =
      parameter * |numerator point| / (denominator point + parameter) := by
    rw [abs_div, abs_mul, abs_of_pos hparameter, abs_of_pos hsum]
  rw [habsolute]
  by_cases hsmallNumerator : |numerator point| < error / 2
  · have hratio : parameter * |numerator point| / (denominator point + parameter) ≤
        |numerator point| := by
      apply (div_le_iff₀ hsum).mpr
      nlinarith only [mul_nonneg hdenominatorPoint (abs_nonneg (numerator point))]
    have hstrict : |numerator point| < error := by
      linarith only [hsmallNumerator, herror]
    exact hratio.trans_lt hstrict
  · have hlargePoint : point ∈ largeNumerator := ⟨hpoint, le_of_not_gt hsmallNumerator⟩
    have hlowerPoint := hlowerBound point hlargePoint
    have hscaledParameter : parameter * (2 * boundPositive) < error * lower :=
      (lt_div_iff₀ (mul_pos (by norm_num) hboundPositive)).mp
        (show parameter < error * lower / (2 * boundPositive) from hsmall)
    have hproduct : parameter * boundPositive < error * lower := by
      nlinarith only [hscaledParameter, mul_nonneg hparameter.le hboundPositive.le]
    have hsource : parameter * |numerator point| ≤ parameter * boundPositive :=
      mul_le_mul_of_nonneg_left (hboundPoint point hpoint) hparameter.le
    have htarget : error * lower ≤ error * (denominator point + parameter) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlowerPoint, hparameter]) herror.le
    exact (div_lt_iff₀ hsum).mpr (hsource.trans_lt (hproduct.trans_le htarget))

theorem deriv_eq_zero_of_nonnegative_near_zero
    (function : ℝ → ℝ) (point : ℝ) (hzero : function point = 0)
    (hnonnegative : ∀ᶠ other in 𝓝 point, 0 ≤ function other) : deriv function point = 0 := by
  have hminimum : IsLocalMin function point := by
    filter_upwards [hnonnegative] with other hother
    simpa only [hzero] using hother
  exact hminimum.deriv_eq_zero

theorem exists_uniform_small_regularized_derivative_on_interval
    (function : ℝ → ℝ) (hsmooth : ContDiff ℝ 1 function) (left right : ℝ)
    (hnonnegative : ∀ point ∈ Icc left right, 0 ≤ function point)
    (hleft : function left = 0 → function =ᶠ[𝓝 left] fun _ : ℝ => 0)
    (hright : function right = 0 → function =ᶠ[𝓝 right] fun _ : ℝ => 0)
    (error : ℝ) (herror : 0 < error) :
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ parameter : ℝ,
      0 < parameter → parameter < threshold → ∀ point ∈ Icc left right,
        |parameter * deriv function point / (function point + parameter)| < error := by
  have hzeroDerivative (point : ℝ) (hpoint : point ∈ Icc left right)
      (hzero : function point = 0) : deriv function point = 0 := by
    by_cases hleftPoint : point = left
    · subst point
      have h := (hleft hzero).deriv_eq
      simpa only [deriv_const] using h
    by_cases hrightPoint : point = right
    · subst point
      have h := (hright hzero).deriv_eq
      simpa only [deriv_const] using h
    have hleftStrict : left < point := lt_of_le_of_ne hpoint.1 (Ne.symm hleftPoint)
    have hrightStrict : point < right := lt_of_le_of_ne hpoint.2 hrightPoint
    apply deriv_eq_zero_of_nonnegative_near_zero function point hzero
    filter_upwards [Ioo_mem_nhds hleftStrict hrightStrict] with other hother
    exact hnonnegative other ⟨hother.1.le, hother.2.le⟩
  exact exists_uniform_small_regularized_ratio isCompact_Icc function (deriv function)
    hsmooth.continuous hsmooth.continuous_deriv_one hnonnegative hzeroDerivative error herror

end

end JSPPenrose.CollarConstraint
