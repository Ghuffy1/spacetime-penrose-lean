module

public import JSPPenrose.DeGiorgiBallCutoff
public import JSPPenrose.UniformNondivergenceH2
public import Mathlib.Analysis.Calculus.Deriv.Support

/-! Second derivative bounds for smooth cutoffs with an arbitrary concentric radius gap. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.CompactFlatHessian

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
open EllipticPdes.Sobolev EllipticPdes.Regularity

private theorem transition_derivative_bounds :
    ∃ first second : ℝ, 0 ≤ first ∧ 0 ≤ second ∧
      (∀ value, |deriv Real.smoothTransition value| ≤ first) ∧
      ∀ value, |deriv (deriv Real.smoothTransition) value| ≤ second := by
  obtain ⟨first, hfirst, hfirstBound⟩ :=
    EllipticPdes.Extension.exists_bound_deriv_smoothTransition
  have hsupport : HasCompactSupport (deriv Real.smoothTransition) :=
    HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (fun _ hpoint => EllipticPdes.Extension.deriv_smoothTransition_eq_zero hpoint)
  have hderivative : ContDiff ℝ (⊤ : ℕ∞) (deriv Real.smoothTransition) :=
    (contDiff_infty_iff_deriv.mp EllipticPdes.Extension.contDiff_smoothTransition).2
  obtain ⟨second, hsecond⟩ := hsupport.deriv.exists_bound_of_continuous
    (hderivative.continuous_deriv (by simp))
  exact ⟨first, second, hfirst, (abs_nonneg _).trans (by simpa using hsecond 0),
    hfirstBound, fun value => by simpa using hsecond value⟩

private theorem ballCutoff_partial (center : SpatialPoint) (inner outer : ℝ)
    (point : SpatialPoint) (index : SpatialIndex) :
    partialD index (DeGiorgi.ballCutoff center inner outer) point =
      (-2 / (outer ^ 2 - inner ^ 2)) *
        (deriv Real.smoothTransition
          ((outer ^ 2 - ‖point - center‖ ^ 2) / (outer ^ 2 - inner ^ 2)) *
          (point - center) index) := by
  unfold partialD
  rw [(DeGiorgi.hasFDerivAt_ballCutoff center inner outer point).fderiv]
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real, smul_eq_mul]
  ring

private theorem squaredDistanceArgument_hasFDerivAt
    (center point : SpatialPoint) (outer denominator : ℝ) :
    HasFDerivAt
      (fun other : SpatialPoint => (outer ^ 2 - ‖other - center‖ ^ 2) / denominator)
      ((-2 / denominator) • innerSL ℝ (point - center)) point := by
  have hnorm : HasFDerivAt (fun other : SpatialPoint => ‖other - center‖ ^ 2)
      (2 • innerSL ℝ (point - center)) point := by
    simpa +instances only [id_eq, ContinuousLinearMap.comp_id] using
      ((hasFDerivAt_id point).sub_const center).norm_sq
  simp only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat] at hnorm
  convert! (hnorm.const_sub (outer ^ 2)).const_mul denominator⁻¹ using 1
  · ext other
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  · ext vector
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring

private theorem ballCutoff_partial_hasFDerivAt
    (center : SpatialPoint) (inner outer : ℝ) (point : SpatialPoint) (column : SpatialIndex) :
    HasFDerivAt (partialD column (DeGiorgi.ballCutoff center inner outer))
      ((-2 / (outer ^ 2 - inner ^ 2)) •
        (deriv Real.smoothTransition
            ((outer ^ 2 - ‖point - center‖ ^ 2) / (outer ^ 2 - inner ^ 2)) •
              (EuclideanSpace.proj column : SpatialPoint →L[ℝ] ℝ) +
          (point - center) column •
            (deriv (deriv Real.smoothTransition)
              ((outer ^ 2 - ‖point - center‖ ^ 2) / (outer ^ 2 - inner ^ 2)) •
                ((-2 / (outer ^ 2 - inner ^ 2)) • innerSL ℝ (point - center))))) point := by
  let denominator := outer ^ 2 - inner ^ 2
  let argument := fun other : SpatialPoint => (outer ^ 2 - ‖other - center‖ ^ 2) / denominator
  have hargument : HasFDerivAt argument
      ((-2 / denominator) • innerSL ℝ (point - center)) point := by
    simpa only [argument] using
      squaredDistanceArgument_hasFDerivAt center point outer denominator
  have hderivative : ContDiff ℝ (⊤ : ℕ∞) (deriv Real.smoothTransition) :=
    (contDiff_infty_iff_deriv.mp EllipticPdes.Extension.contDiff_smoothTransition).2
  have hprofile := ((hderivative.differentiable (by simp)) (argument point)).hasDerivAt
  let projection : SpatialPoint →L[ℝ] ℝ := EuclideanSpace.proj column
  have hcoordinate : HasFDerivAt (fun other : SpatialPoint => (other - center) column)
      projection point := by
    simpa only [projection, EuclideanSpace.coe_proj, PiLp.sub_apply] using
      (projection.hasFDerivAt (x := point)).sub_const (center column)
  have hproduct := (((hprofile.comp_hasFDerivAt point hargument).mul hcoordinate).const_mul
    (-2 / denominator))
  have hfirst : partialD column (DeGiorgi.ballCutoff center inner outer) =
      fun other => (-2 / denominator) *
        (deriv Real.smoothTransition (argument other) * (other - center) column) := by
    funext other
    exact ballCutoff_partial center inner outer other column
  rw [hfirst]
  simpa only [Pi.mul_apply, Function.comp_apply, argument, denominator, projection] using hproduct

private theorem second_partial_scalar_identity
    (denominator firstDerivative secondDerivative rowValue columnValue diagonal : ℝ) :
    (-2 / denominator) * (firstDerivative * diagonal +
      columnValue * (secondDerivative * ((-2 / denominator) * rowValue))) =
      (4 / denominator ^ 2) * secondDerivative * rowValue * columnValue -
        (2 / denominator) * firstDerivative * diagonal := by
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

private theorem ballCutoff_second_partial (center : SpatialPoint) (inner outer : ℝ)
    (point : SpatialPoint) (row column : SpatialIndex) :
    partialD row (partialD column (DeGiorgi.ballCutoff center inner outer)) point =
      (4 / (outer ^ 2 - inner ^ 2) ^ 2) *
        deriv (deriv Real.smoothTransition)
          ((outer ^ 2 - ‖point - center‖ ^ 2) / (outer ^ 2 - inner ^ 2)) *
            (point - center) row * (point - center) column -
      (2 / (outer ^ 2 - inner ^ 2)) *
        deriv Real.smoothTransition
          ((outer ^ 2 - ‖point - center‖ ^ 2) / (outer ^ 2 - inner ^ 2)) *
            (if row = column then 1 else 0) := by
  have hproduct := ballCutoff_partial_hasFDerivAt center inner outer point column
  change (fderiv ℝ (partialD column (DeGiorgi.ballCutoff center inner outer)) point)
    (EuclideanSpace.single row 1) = _
  rw [hproduct.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    innerSL_apply_apply, EuclideanSpace.coe_proj,
    EuclideanSpace.inner_single_right, PiLp.single_apply, RCLike.conj_to_real,
    one_mul, smul_eq_mul, Function.comp_apply]
  simpa only [mul_assoc, eq_comm] using second_partial_scalar_identity
    (outer ^ 2 - inner ^ 2)
    (deriv Real.smoothTransition
      ((outer ^ 2 - ‖point - center‖ ^ 2) / (outer ^ 2 - inner ^ 2)))
    (deriv (deriv Real.smoothTransition)
      ((outer ^ 2 - ‖point - center‖ ^ 2) / (outer ^ 2 - inner ^ 2)))
    ((point - center) row) ((point - center) column)
    (if row = column then 1 else 0)

private theorem ballCutoff_second_bound (first second : ℝ) (hfirst : 0 ≤ first)
    (hsecond : 0 ≤ second)
    (hfirstBound : ∀ value, |deriv Real.smoothTransition value| ≤ first)
    (hsecondBound : ∀ value, |deriv (deriv Real.smoothTransition) value| ≤ second)
    (center : SpatialPoint) {inner outer : ℝ} (hinner : 0 ≤ inner) (hradii : inner < outer)
    (point : SpatialPoint) (row column : SpatialIndex) :
    |partialD row (partialD column (DeGiorgi.ballCutoff center inner outer)) point| ≤
      (4 * second + 2 * first) / (outer - inner) ^ 2 := by
  have houter : 0 < outer := lt_of_le_of_lt hinner hradii
  have hgap : 0 < outer - inner := sub_pos.mpr hradii
  have hsum : 0 < outer + inner := by linarith
  have hdenominator : 0 < outer ^ 2 - inner ^ 2 := by nlinarith
  by_cases houtside : outer < ‖point - center‖
  · have hnotSupport : point ∉ tsupport (DeGiorgi.ballCutoff center inner outer) := by
      intro hpoint
      have hmem := DeGiorgi.ballCutoff_support center hinner hradii hpoint
      exact (not_le.mpr houtside) (by simpa only [mem_closedBall, dist_eq_norm] using hmem)
    have hnotPartial : point ∉ tsupport (partialD column (DeGiorgi.ballCutoff center inner outer)) :=
      fun hpoint => hnotSupport (tsupport_partialD_subset column _ hpoint)
    change |(fderiv ℝ (partialD column (DeGiorgi.ballCutoff center inner outer)) point)
      (EuclideanSpace.single row 1)| ≤ _
    simp only [fderiv_of_notMem_tsupport ℝ hnotPartial,
      ContinuousLinearMap.zero_apply, abs_zero]
    positivity
  · have hnorm : ‖point - center‖ ≤ outer := le_of_not_gt houtside
    have hrow : |(point - center) row| ≤ outer := by
      calc
        _ ≤ ‖point - center‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (point - center) row
        _ ≤ outer := hnorm
    have hcolumn : |(point - center) column| ≤ outer := by
      calc
        _ ≤ ‖point - center‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (point - center) column
        _ ≤ outer := hnorm
    have hdelta : |(if row = column then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    have hquadratic : (4 / (outer ^ 2 - inner ^ 2) ^ 2) * second * outer * outer ≤
        4 * second / (outer - inner) ^ 2 := by
      rw [show (4 / (outer ^ 2 - inner ^ 2) ^ 2) * second * outer * outer =
        (4 * second * outer ^ 2) / (outer ^ 2 - inner ^ 2) ^ 2 by ring]
      apply (div_le_div_iff₀ (sq_pos_of_pos hdenominator) (sq_pos_of_pos hgap)).mpr
      have hbase : outer ^ 2 ≤ (outer + inner) ^ 2 := by
        nlinarith [mul_nonneg houter.le hinner, sq_nonneg inner]
      have hscaled := mul_le_mul_of_nonneg_left hbase
        (show 0 ≤ 4 * second * (outer - inner) ^ 2 by positivity)
      convert hscaled using 1 <;> ring
    have hlinear : (2 / (outer ^ 2 - inner ^ 2)) * first ≤
        2 * first / (outer - inner) ^ 2 := by
      have hbase : (outer - inner) ^ 2 ≤ outer ^ 2 - inner ^ 2 := by
        nlinarith [mul_nonneg hinner hgap.le]
      have hinverse := one_div_le_one_div_of_le (sq_pos_of_pos hgap) hbase
      have h := mul_le_mul_of_nonneg_left hinverse (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hfirst)
      convert h using 1 <;> ring
    rw [ballCutoff_second_partial]
    refine (abs_sub _ _).trans ?_
    have hfirstTerm := mul_le_mul
      (mul_le_mul (hsecondBound
        ((outer ^ 2 - ‖point - center‖ ^ 2) / (outer ^ 2 - inner ^ 2))) hrow (abs_nonneg _) hsecond)
      hcolumn (abs_nonneg _) (mul_nonneg hsecond houter.le)
    have hsecondTerm := mul_le_mul
      (hfirstBound ((outer ^ 2 - ‖point - center‖ ^ 2) / (outer ^ 2 - inner ^ 2)))
      hdelta (abs_nonneg _) hfirst
    have hfirstScaled := mul_le_mul_of_nonneg_left hfirstTerm
      (show 0 ≤ 4 / (outer ^ 2 - inner ^ 2) ^ 2 by positivity)
    have hsecondScaled := mul_le_mul_of_nonneg_left hsecondTerm
      (show 0 ≤ 2 / (outer ^ 2 - inner ^ 2) by positivity)
    simp only [abs_mul, abs_of_nonneg (show 0 ≤ 4 / (outer ^ 2 - inner ^ 2) ^ 2 by positivity),
      abs_of_nonneg (show 0 ≤ 2 / (outer ^ 2 - inner ^ 2) by positivity)]
    calc
      _ ≤ (4 / (outer ^ 2 - inner ^ 2) ^ 2) * second * outer * outer +
          (2 / (outer ^ 2 - inner ^ 2)) * first := by nlinarith only [hfirstScaled, hsecondScaled]
      _ ≤ 4 * second / (outer - inner) ^ 2 + 2 * first / (outer - inner) ^ 2 :=
        add_le_add hquadratic hlinear
      _ = _ := by ring

theorem exists_concentric_second_order_cutoff :
    ∃ constant ≥ (1 : ℝ), ∀ (center : SpatialPoint) {inner outer : ℝ},
      0 ≤ inner → inner < outer →
      ∃ cutoff : SpatialPoint → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) cutoff ∧ HasCompactSupport cutoff ∧
        tsupport cutoff ⊆ closedBall center outer ∧
        (∀ point ∈ closedBall center inner, cutoff =ᶠ[𝓝 point] (fun _ => 1)) ∧
        (∀ point, |cutoff point| ≤ 1) ∧
        (∀ point row, |partialD row cutoff point| ≤ constant / (outer - inner)) ∧
        (∀ point row column, |partialD row (partialD column cutoff) point| ≤
          constant / (outer - inner) ^ 2) := by
  obtain ⟨first, second, hfirst, hsecond, hfirstBound, hsecondBound⟩ := transition_derivative_bounds
  obtain ⟨gradientConstant, hgradientConstant, hgradient⟩ := DeGiorgi.exists_ballCutoff_gradient_bound
  let secondConstant := 4 * second + 2 * first
  let constant := 1 + 2 * gradientConstant + 4 * secondConstant
  have hsecondConstant : 0 ≤ secondConstant := by dsimp only [secondConstant]; positivity
  refine ⟨constant, by dsimp only [constant]; linarith, ?_⟩
  intro center inner outer hinner hradii
  let lower := (3 * inner + outer) / 4
  let upper := (inner + 3 * outer) / 4
  have hlower : inner < lower := by dsimp only [lower]; linarith
  have hmiddle : lower < upper := by dsimp only [lower, upper]; linarith
  have hupper : upper < outer := by dsimp only [upper]; linarith
  have hlowerNonnegative : 0 ≤ lower := hinner.trans hlower.le
  have hgap : 0 < outer - inner := sub_pos.mpr hradii
  have hmiddleGap : upper - lower = (outer - inner) / 2 := by dsimp only [lower, upper]; ring
  let cutoff := DeGiorgi.ballCutoff center lower upper
  have hsupport : tsupport cutoff ⊆ closedBall center upper :=
    DeGiorgi.ballCutoff_support center hlowerNonnegative hmiddle
  refine ⟨cutoff, DeGiorgi.ballCutoff_smooth center lower upper,
    (isCompact_closedBall center upper).of_isClosed_subset (isClosed_tsupport _) hsupport,
    hsupport.trans (closedBall_subset_closedBall hupper.le), ?_, ?_, ?_, ?_⟩
  · intro point hpoint
    filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball hlower hpoint)] with other hother
    exact DeGiorgi.ballCutoff_eq_one center hlowerNonnegative hmiddle (ball_subset_closedBall hother)
  · intro point
    rw [abs_of_nonneg (DeGiorgi.ballCutoff_bounds center lower upper point).1]
    exact (DeGiorgi.ballCutoff_bounds center lower upper point).2
  · intro point row
    calc
      _ ≤ ‖gradient cutoff point‖ := abs_partialD_le_norm_gradient cutoff point row
      _ ≤ gradientConstant / (upper - lower) := hgradient center hlowerNonnegative hmiddle point
      _ = (2 * gradientConstant) / (outer - inner) := by
        rw [hmiddleGap]
        field_simp [hgap.ne'] <;> ring
      _ ≤ constant / (outer - inner) := by
        apply div_le_div_of_nonneg_right _ hgap.le
        dsimp only [constant]
        linarith
  · intro point row column
    calc
      _ ≤ secondConstant / (upper - lower) ^ 2 :=
        ballCutoff_second_bound first second hfirst hsecond hfirstBound hsecondBound
          center hlowerNonnegative hmiddle point row column
      _ = (4 * secondConstant) / (outer - inner) ^ 2 := by
        rw [hmiddleGap]
        field_simp [hgap.ne'] <;> ring
      _ ≤ constant / (outer - inner) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        dsimp only [constant]
        linarith

end JSPPenrose.CompactFlatHessian
