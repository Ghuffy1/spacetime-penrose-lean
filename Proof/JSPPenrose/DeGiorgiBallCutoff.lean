module

public import EllipticPdes.Extension.Cutoff
public import EllipticPdes.Regularity.Caccioppoli
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
Quantitative smooth cutoffs between concentric balls. The derivative
bound has the inverse-radius-gap scale used in De Giorgi iteration.
-/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev

def ballCutoff {dimension : ℕ} (center : EuclideanSpace ℝ (Fin dimension))
    (innerRadius outerRadius : ℝ) (point : EuclideanSpace ℝ (Fin dimension)) : ℝ :=
  Real.smoothTransition ((outerRadius ^ 2 - ‖point - center‖ ^ 2) /
    (outerRadius ^ 2 - innerRadius ^ 2))

theorem ballCutoff_smooth {dimension : ℕ} (center : EuclideanSpace ℝ (Fin dimension))
    (innerRadius outerRadius : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (ballCutoff center innerRadius outerRadius) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _)

theorem ballCutoff_bounds {dimension : ℕ} (center : EuclideanSpace ℝ (Fin dimension))
    (innerRadius outerRadius : ℝ) (point : EuclideanSpace ℝ (Fin dimension)) :
    0 ≤ ballCutoff center innerRadius outerRadius point ∧
      ballCutoff center innerRadius outerRadius point ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem ballCutoff_eq_one {dimension : ℕ} (center : EuclideanSpace ℝ (Fin dimension))
    {innerRadius outerRadius : ℝ} (hinner : 0 ≤ innerRadius) (hgap : innerRadius < outerRadius)
    {point : EuclideanSpace ℝ (Fin dimension)} (hpoint : point ∈ closedBall center innerRadius) :
    ballCutoff center innerRadius outerRadius point = 1 := by
  have hdenominator : 0 < outerRadius ^ 2 - innerRadius ^ 2 := by nlinarith
  have hnorm : ‖point - center‖ ≤ innerRadius := by simpa only [mem_closedBall, dist_eq_norm] using hpoint
  have hsquare := (sq_le_sq₀ (norm_nonneg _) hinner).mpr hnorm
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ hdenominator, one_mul]
  linarith

theorem ballCutoff_eq_zero {dimension : ℕ} (center : EuclideanSpace ℝ (Fin dimension))
    {innerRadius outerRadius : ℝ} (hinner : 0 ≤ innerRadius) (hgap : innerRadius < outerRadius)
    {point : EuclideanSpace ℝ (Fin dimension)} (hpoint : outerRadius ≤ dist point center) :
    ballCutoff center innerRadius outerRadius point = 0 := by
  have hdenominator : 0 < outerRadius ^ 2 - innerRadius ^ 2 := by nlinarith
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ hdenominator.le
  have hnorm : outerRadius ≤ ‖point - center‖ := hpoint
  nlinarith

theorem ballCutoff_support {dimension : ℕ} (center : EuclideanSpace ℝ (Fin dimension))
    {innerRadius outerRadius : ℝ} (hinner : 0 ≤ innerRadius) (hgap : innerRadius < outerRadius) :
    tsupport (ballCutoff center innerRadius outerRadius) ⊆ closedBall center outerRadius := by
  apply closure_minimal _ isClosed_closedBall
  intro point hpoint
  by_contra houtside
  change ¬dist point center ≤ outerRadius at houtside
  have hnorm : outerRadius ≤ dist point center := le_of_lt (not_le.mp houtside)
  exact hpoint (ballCutoff_eq_zero center hinner hgap hnorm)

theorem hasFDerivAt_ballCutoff {dimension : ℕ} (center : EuclideanSpace ℝ (Fin dimension))
    (innerRadius outerRadius : ℝ) (point : EuclideanSpace ℝ (Fin dimension)) :
    HasFDerivAt (ballCutoff center innerRadius outerRadius)
      ((-(2 * deriv Real.smoothTransition ((outerRadius ^ 2 - ‖point - center‖ ^ 2) /
          (outerRadius ^ 2 - innerRadius ^ 2)) / (outerRadius ^ 2 - innerRadius ^ 2))) •
        innerSL ℝ (point - center)) point := by
  have hnorm : HasFDerivAt
      (fun other : EuclideanSpace ℝ (Fin dimension) => ‖other - center‖ ^ 2)
      (2 • innerSL ℝ (point - center)) point := by
    simpa +instances only [id_eq, ContinuousLinearMap.comp_id] using
      ((hasFDerivAt_id point).sub_const center).norm_sq
  have hargument : HasFDerivAt
      (fun other : EuclideanSpace ℝ (Fin dimension) =>
        (outerRadius ^ 2 - ‖other - center‖ ^ 2) / (outerRadius ^ 2 - innerRadius ^ 2))
      ((-2 / (outerRadius ^ 2 - innerRadius ^ 2)) • innerSL ℝ (point - center)) point := by
    convert! (hnorm.const_sub (outerRadius ^ 2)).const_mul
      (outerRadius ^ 2 - innerRadius ^ 2)⁻¹ using 1
    · ext other
      simp only [div_eq_inv_mul]
    · ext vector
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
  have htransition : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((outerRadius ^ 2 - ‖point - center‖ ^ 2) /
        (outerRadius ^ 2 - innerRadius ^ 2)))
      ((outerRadius ^ 2 - ‖point - center‖ ^ 2) / (outerRadius ^ 2 - innerRadius ^ 2)) :=
    (EllipticPdes.Extension.contDiff_smoothTransition.differentiable (by simp) _).hasDerivAt
  convert! htransition.comp_hasFDerivAt point hargument using 1
  ext vector
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.neg_apply, smul_eq_mul]
  ring

theorem exists_ballCutoff_gradient_bound :
    ∃ constant ≥ (0 : ℝ), ∀ {dimension : ℕ} (center : EuclideanSpace ℝ (Fin dimension))
      {innerRadius outerRadius : ℝ}, 0 ≤ innerRadius → innerRadius < outerRadius →
      ∀ point, ‖gradient (ballCutoff center innerRadius outerRadius) point‖ ≤
        constant / (outerRadius - innerRadius) := by
  obtain ⟨constant, hconstant, hderivative⟩ := EllipticPdes.Extension.exists_bound_deriv_smoothTransition
  refine ⟨2 * constant, by positivity, ?_⟩
  intro dimension center innerRadius outerRadius hinner hgap point
  have hgapPositive : 0 < outerRadius - innerRadius := sub_pos.mpr hgap
  have hsumPositive : 0 < outerRadius + innerRadius := by linarith
  have hdenominator : 0 < outerRadius ^ 2 - innerRadius ^ 2 := by nlinarith
  have hformula : gradient (ballCutoff center innerRadius outerRadius) point =
      (-(2 * deriv Real.smoothTransition ((outerRadius ^ 2 - ‖point - center‖ ^ 2) /
        (outerRadius ^ 2 - innerRadius ^ 2)) / (outerRadius ^ 2 - innerRadius ^ 2))) • (point - center) := by
    rw [gradient, (hasFDerivAt_ballCutoff center innerRadius outerRadius point).fderiv]
    rw [map_smul]
    congr 1
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dimension))).symm_apply_apply _
  by_cases houtside : outerRadius < ‖point - center‖
  · have hargument : (outerRadius ^ 2 - ‖point - center‖ ^ 2) /
        (outerRadius ^ 2 - innerRadius ^ 2) < 0 := by
      apply div_neg_of_neg_of_pos _ hdenominator
      nlinarith
    have hzero := EllipticPdes.Extension.deriv_smoothTransition_eq_zero
      (show (outerRadius ^ 2 - ‖point - center‖ ^ 2) /
        (outerRadius ^ 2 - innerRadius ^ 2) ∉ Icc (0 : ℝ) 1 from fun h => (not_le.mpr hargument) h.1)
    rw [hformula, hzero]
    simp only [mul_zero, neg_zero, zero_div, zero_smul, norm_zero]
    positivity
  · have hnorm : ‖point - center‖ ≤ outerRadius := not_lt.mp houtside
    rw [hformula, norm_smul, Real.norm_eq_abs, abs_neg, abs_div,
      abs_of_pos hdenominator, abs_mul, show |(2 : ℝ)| = 2 from by norm_num]
    calc
      _ ≤ (2 * constant / (outerRadius ^ 2 - innerRadius ^ 2)) * outerRadius := by
        gcongr
        exact hderivative _
      _ ≤ 2 * constant / (outerRadius - innerRadius) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hdenominator hgapPositive]
        nlinarith [mul_nonneg (mul_nonneg hconstant hinner) hgapPositive.le]

theorem exists_ball_test_gradient_bound :
    ∃ constant ≥ (0 : ℝ), ∀ {dimension : ℕ} (center : EuclideanSpace ℝ (Fin dimension))
      {innerRadius outerRadius : ℝ}, 0 ≤ innerRadius → innerRadius < outerRadius →
      ∃ cutoff : EuclideanSpace ℝ (Fin dimension) → ℝ,
        IsTestFn (ball center outerRadius) cutoff ∧
        (∀ point, 0 ≤ cutoff point ∧ cutoff point ≤ 1) ∧
        EqOn cutoff (fun _ => 1) (closedBall center innerRadius) ∧
        ∀ point, ‖gradient cutoff point‖ ≤ constant / (outerRadius - innerRadius) := by
  obtain ⟨constant, hconstant, hbound⟩ := exists_ballCutoff_gradient_bound
  refine ⟨2 * constant, by positivity, ?_⟩
  intro dimension center innerRadius outerRadius hinner hgap
  let middle := (innerRadius + outerRadius) / 2
  have hfirst : innerRadius < middle := by dsimp only [middle]; linarith
  have hsecond : middle < outerRadius := by dsimp only [middle]; linarith
  refine ⟨ballCutoff center innerRadius middle,
    ⟨ballCutoff_smooth center innerRadius middle, ?_, ?_⟩,
    ballCutoff_bounds center innerRadius middle, ?_, ?_⟩
  · exact (isCompact_closedBall center middle).of_isClosed_subset (isClosed_tsupport _)
      (ballCutoff_support center hinner hfirst)
  · exact (ballCutoff_support center hinner hfirst).trans
      (closedBall_subset_ball hsecond)
  · intro point hpoint
    exact ballCutoff_eq_one center hinner hfirst hpoint
  · intro point
    calc
      _ ≤ constant / (middle - innerRadius) := hbound center hinner hfirst point
      _ = 2 * constant / (outerRadius - innerRadius) := by
        have hmiddleGap : middle - innerRadius = (outerRadius - innerRadius) / 2 := by
          dsimp only [middle]
          ring
        rw [hmiddleGap]
        field_simp
        <;> ring

end

end JSPPenrose.DeGiorgi
