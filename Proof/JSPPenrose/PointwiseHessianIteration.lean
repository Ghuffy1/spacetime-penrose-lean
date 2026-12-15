module

public import JSPPenrose.GeometricExcessStep
public import JSPPenrose.CampanatoIteration
public import JSPPenrose.SmallBallIntegralBound

/-!
Uniform RMS excess and mean bounds on geometric balls give a pointwise
Hessian bound. The two recurrences are supplied by the actual comparison
step and the nested-mean identity in the subsequent PDE application.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

theorem pointwise_hessian_of_geometric_recurrences
    (function : SpatialPoint → ℝ) (center : SpatialPoint)
    (radius ratio exponent sourceBound coefficientBound perturbation meanGrowth : ℝ)
    (hradius : 0 < radius) (hratio : 0 < ratio) (hratioOne : ratio < 1)
    (hexponent : 0 < exponent) (hsourceBound : 0 ≤ sourceBound)
    (hcoefficientBound : 0 ≤ coefficientBound) (hperturbation : 0 ≤ perturbation)
    (hmeanGrowth : 0 ≤ meanGrowth)
    (hfunction : ∀ point ∈ closedBall center radius, ContDiffAt ℝ (⊤ : ℕ∞) function point)
    (herrorStep : ∀ index : ℕ,
      hessianRmsExcess function (closedBall center (radius * ratio ^ (index + 1))) ≤
        (1 / 2 : ℝ) * hessianRmsExcess function (closedBall center (radius * ratio ^ index)) +
          perturbation * (radius * ratio ^ index) ^ exponent *
            (sourceBound + coefficientBound *
              (‖hessianMean function (closedBall center (radius * ratio ^ index))‖ +
                hessianRmsExcess function (closedBall center (radius * ratio ^ index)))))
    (hmeanStep : ∀ index : ℕ,
      ‖hessianMean function (closedBall center (radius * ratio ^ (index + 1)))‖ ≤
        ‖hessianMean function (closedBall center (radius * ratio ^ index))‖ +
          meanGrowth * hessianRmsExcess function (closedBall center (radius * ratio ^ index))) :
    let coupling := 2 * (meanGrowth + 1)
    let bound :=
      (‖hessianMean function (closedBall center radius)‖ +
        coupling * hessianRmsExcess function (closedBall center radius) + sourceBound) *
      Real.exp (coupling * perturbation * (coefficientBound + 1) *
        (radius ^ exponent / (1 - ratio ^ exponent)))
    ‖frobeniusHessian function center‖ ≤ bound := by
  let radii : ℕ → ℝ := fun index => radius * ratio ^ index
  let error : ℕ → ℝ := fun index => hessianRmsExcess function (closedBall center (radii index))
  let mean : ℕ → ℝ := fun index => ‖hessianMean function (closedBall center (radii index))‖
  let coupling := 2 * (meanGrowth + 1)
  let bound := (mean 0 + coupling * error 0 + sourceBound) *
    Real.exp (coupling * perturbation * (coefficientBound + 1) *
      (radius ^ exponent / (1 - ratio ^ exponent)))
  have hcoupling : 1 ≤ coupling := by dsimp [coupling]; linarith
  have hcouplingNonnegative : 0 ≤ coupling := le_trans zero_le_one hcoupling
  have hbound : 0 ≤ bound := by
    exact mul_nonneg
      (add_nonneg
        (add_nonneg (norm_nonneg _)
          (mul_nonneg hcouplingNonnegative
            (hessianRmsExcess_nonnegative function (closedBall center (radii 0)))))
        hsourceBound)
      (Real.exp_pos _).le
  have hsequence := CampanatoIteration.coupled_geometric_sequences_bound
    (error := error) (mean := mean) (contraction := (1 / 2 : ℝ))
    (perturbation := perturbation) (meanGrowth := meanGrowth)
    (sourceBound := sourceBound) (driftBound := coefficientBound)
    (initialRadius := radius) (ratio := ratio) (exponent := exponent)
    (fun index => hessianRmsExcess_nonnegative _ _) (fun index => norm_nonneg _)
    (by norm_num) (by norm_num) hperturbation hmeanGrowth hsourceBound hcoefficientBound
    hradius.le hratio.le hratioOne hexponent herrorStep hmeanStep
  have hcouplingIdentity : (meanGrowth + 1) / (1 - (1 / 2 : ℝ)) = coupling := by
    dsimp only [coupling]
    norm_num <;> ring
  have hsequenceBound (index : ℕ) : mean index + coupling * error index ≤ bound := by
    have h := hsequence index
    simpa only [hcouplingIdentity, bound] using h
  have hsumBound (index : ℕ) : mean index + error index ≤ bound := by
    have hscaled : error index ≤ coupling * error index := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoupling
        (hessianRmsExcess_nonnegative function (closedBall center (radii index)))
    linarith [hsequenceBound index]
  have henergy (index : ℕ) : error index ^ 2 + mean index ^ 2 ≤ bound ^ 2 := by
    have herror : 0 ≤ error index := hessianRmsExcess_nonnegative _ _
    have hmean : 0 ≤ mean index := norm_nonneg _
    have hsquare := (sq_le_sq₀ (add_nonneg hmean herror) hbound).mpr (hsumBound index)
    nlinarith only [hsquare, mul_nonneg herror hmean]
  have hradii (index : ℕ) : 0 < radii index := mul_pos hradius (pow_pos hratio _)
  have hradiiLe (index : ℕ) : radii index ≤ radius := by
    have hpower : ratio ^ index ≤ 1 := pow_le_one₀ hratio.le hratioOne.le
    simpa only [radii, mul_one] using mul_le_mul_of_nonneg_left hpower hradius.le
  have hball (index : ℕ) : closedBall center (radii index) ⊆ closedBall center radius :=
    closedBall_subset_closedBall (hradiiLe index)
  have hlimit : Tendsto radii atTop (𝓝 0) := by
    simpa only [mul_zero, radii] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hratio.le hratioOne).const_mul radius
  have hintegral (index : ℕ) :
      (∫ point in closedBall center (radii index), ‖frobeniusHessian function point‖ ^ 2) ≤
        bound ^ 2 * volume.real (closedBall center (radii index)) := by
    let region := closedBall center (radii index)
    let : IsFiniteMeasure (volume.restrict region) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
    have hvolume : 0 < volume.real region := closedBall_real_volume_positive center (hradii index)
    have hsmooth : ∀ point ∈ region, ContDiffAt ℝ (⊤ : ℕ∞) function point :=
      fun point hpoint => hfunction point (hball index hpoint)
    have hmem := frobeniusHessian_memLp_of_smooth function region
      (isCompact_closedBall _ _) isClosed_closedBall.measurableSet hsmooth
    simp only [norm_frobeniusHessian_sq]
    rw [hessian_energy_eq_normalized_mul_volume function region hvolume hmem]
    exact mul_le_mul_of_nonneg_right (henergy index) hvolume.le
  have hpoint := norm_le_of_shrinking_ball_square_integral_bounds
    (frobeniusHessian function) center radius bound hradius hbound
    (continuousOn_frobeniusHessian function _ hfunction) radii hradii hlimit hintegral
  simpa only [bound, mean, error, radii, pow_zero, mul_one] using hpoint

end

end JSPPenrose.CompactFlatHessian
