module

public import JSPPenrose.CollarRegularizedDerivative
public import JSPPenrose.CollarStrictDEC

/-!
The second collar interval has zero tangential momentum. Compact positivity
of its lapse turns the regularized derivative estimate into a uniform normal
momentum bound and then into a strict dominant-energy margin.
-/

@[expose] public section

namespace JSPPenrose.CollarConstraint

noncomputable section

open Filter Set
open scoped Topology

theorem exists_small_parameter_controlling_normal_momentum_on_compact
    {X : Type*} [TopologicalSpace X] {region : Set X} (hcompact : IsCompact region)
    (denominator numerator lapse : X → ℝ) (hdenominator : Continuous denominator)
    (hnumerator : Continuous numerator) (hlapse : Continuous lapse)
    (hnonnegative : ∀ point ∈ region, 0 ≤ denominator point)
    (hzero : ∀ point ∈ region, denominator point = 0 → numerator point = 0)
    (hlapsePositive : ∀ point ∈ region, 0 < lapse point) (gap : ℝ) (hgap : 0 < gap) :
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ parameter : ℝ,
      0 < parameter → parameter < threshold → ∀ point ∈ region,
        |(-2 : ℝ) * (parameter * numerator point / (denominator point + parameter)) /
          lapse point| < gap / 8 := by
  obtain ⟨lower, hlower, hlowerBound⟩ :=
    hcompact.exists_forall_le' hlapse.continuousOn hlapsePositive
  have herror : 0 < gap * lower / 16 :=
    div_pos (mul_pos hgap hlower) (by norm_num)
  obtain ⟨threshold, hthreshold, hsmall⟩ :=
    exists_uniform_small_regularized_ratio hcompact denominator numerator hdenominator hnumerator
      hnonnegative hzero (gap * lower / 16) herror
  refine ⟨threshold, hthreshold, ?_⟩
  intro parameter hparameter hparameterSmall point hpoint
  have hratio := hsmall parameter hparameter hparameterSmall point hpoint
  have hlapsePoint := hlapsePositive point hpoint
  have hlowerPoint := hlowerBound point hpoint
  rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos hlapsePoint]
  apply (div_lt_iff₀ hlapsePoint).mpr
  have hscaled := mul_le_mul_of_nonneg_left hlowerPoint hgap.le
  nlinarith only [hratio, hscaled]

theorem exists_small_parameter_controlling_normal_momentum
    (function lapse : ℝ → ℝ) (hsmooth : ContDiff ℝ 1 function)
    (hlapse : Continuous lapse) (left right : ℝ)
    (hnonnegative : ∀ point ∈ Icc left right, 0 ≤ function point)
    (hleft : function left = 0 → function =ᶠ[𝓝 left] fun _ : ℝ => 0)
    (hright : function right = 0 → function =ᶠ[𝓝 right] fun _ : ℝ => 0)
    (hlapsePositive : ∀ point ∈ Icc left right, 0 < lapse point)
    (gap : ℝ) (hgap : 0 < gap) :
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ parameter : ℝ,
      0 < parameter → parameter < threshold → ∀ point ∈ Icc left right,
        |(-2 : ℝ) * (parameter * deriv function point / (function point + parameter)) /
          lapse point| < gap / 8 := by
  obtain ⟨lower, hlower, hlowerBound⟩ :=
    isCompact_Icc.exists_forall_le' hlapse.continuousOn hlapsePositive
  have herror : 0 < gap * lower / 16 :=
    div_pos (mul_pos hgap hlower) (by norm_num)
  obtain ⟨threshold, hthreshold, hsmall⟩ :=
    exists_uniform_small_regularized_derivative_on_interval function hsmooth left right
      hnonnegative hleft hright (gap * lower / 16) herror
  refine ⟨threshold, hthreshold, ?_⟩
  intro parameter hparameter hparameterSmall point hpoint
  have hratio := hsmall parameter hparameter hparameterSmall point hpoint
  have hlapsePoint := hlapsePositive point hpoint
  have hlowerPoint := hlowerBound point hpoint
  rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos hlapsePoint]
  apply (div_lt_iff₀ hlapsePoint).mpr
  have hscaled := mul_le_mul_of_nonneg_left hlowerPoint hgap.le
  nlinarith only [hratio, hscaled]

theorem exists_small_parameter_for_zero_tangential_energy_margin
    (function lapse : ℝ → ℝ) (hsmooth : ContDiff ℝ 1 function)
    (hlapse : Continuous lapse) (left right : ℝ)
    (hnonnegative : ∀ point ∈ Icc left right, 0 ≤ function point)
    (hleft : function left = 0 → function =ᶠ[𝓝 left] fun _ : ℝ => 0)
    (hright : function right = 0 → function =ᶠ[𝓝 right] fun _ : ℝ => 0)
    (hlapsePositive : ∀ point ∈ Icc left right, 0 < lapse point)
    (gap : ℝ) (hgap : 0 < gap) :
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ parameter : ℝ,
      0 < parameter → parameter < threshold → ∀ point ∈ Icc left right,
        ∀ energy normal : ℝ,
          normal = (-2 : ℝ) *
            (parameter * deriv function point / (function point + parameter)) / lapse point →
          gap / 2 ≤ energy + normal →
          gap / 4 ≤ energy - Real.sqrt (normal ^ 2) := by
  obtain ⟨threshold, hthreshold, hnormalBound⟩ :=
    exists_small_parameter_controlling_normal_momentum function lapse hsmooth hlapse left right
      hnonnegative hleft hright hlapsePositive gap hgap
  refine ⟨threshold, hthreshold, ?_⟩
  intro parameter hparameter hparameterSmall point hpoint energy normal hnormal hnull
  have habsolute : |normal| < gap / 8 := by
    rw [hnormal]
    exact hnormalBound parameter hparameter hparameterSmall point hpoint
  exact second_interval_energy_margin energy normal gap hgap.le hnull
    ((le_abs_self normal).trans habsolute.le)

end

end JSPPenrose.CollarConstraint
