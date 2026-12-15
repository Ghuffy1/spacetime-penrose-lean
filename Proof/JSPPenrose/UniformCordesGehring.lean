module

public import JSPPenrose.CordesPowerReverseHolder
public import JSPPenrose.PowerMomentBudgets
public import JSPPenrose.HigherHessianIntegrability

/-! A common higher Hessian moment from the actual measurable-coefficient equation. -/

@[expose] public section

noncomputable section

namespace JSPPenrose.CompactFlatHessian

open Filter MeasureTheory Metric Set
open scoped ENNReal BigOperators

theorem exists_uniform_cordes_hessian_higher_moment
    (matrixBound defect : ℝ) (hmatrix : 0 ≤ matrixBound)
    (hdefect : 0 ≤ defect) (hdefectSmall : defect < 1) :
    ∃ increment : ℝ, 0 < increment ∧ increment ≤ 1 / 3 ∧
      ∀ (center : SpatialPoint) (innerRadius outerRadius sourceBound energyBound : ℝ),
        0 ≤ innerRadius → innerRadius < outerRadius →
        0 ≤ sourceBound → 0 ≤ energyBound →
        ∃ bound : ℝ, 0 ≤ bound ∧
          ∀ (coefficient : TensorField) (function source : SpatialPoint → ℝ),
            ContDiff ℝ (⊤ : ℕ∞) function →
            (∀ row column, AEStronglyMeasurable (fun point => coefficient point row column) volume) →
            ContinuousOn source (ball center outerRadius) →
            (∀ point ∈ ball center outerRadius, |source point| ≤ sourceBound) →
            (∀ point ∈ ball center outerRadius,
              (∑ row : SpatialIndex, ∑ column : SpatialIndex,
                (coefficient point row column - (1 : CovariantTensor) row column) ^ 2) ≤ defect ^ 2) →
            (∀ point ∈ ball center outerRadius, ∀ row column,
              |coefficient point row column| ≤ matrixBound) →
            (∀ point ∈ ball center outerRadius, principalValue coefficient function point = source point) →
            (∫ point in ball center outerRadius, hessianSquare function point) ≤ energyBound →
            (∫⁻ point in ball center innerRadius,
              ENNReal.ofReal (((‖frobeniusHessian function point‖ + sourceBound) ^ (6 / 5 : ℝ)) ^
                ((5 / 3 : ℝ) + increment))) ≤ ENNReal.ofReal bound ∧
            (∫⁻ point in ball center innerRadius,
              ENNReal.ofReal (‖frobeniusHessian function point‖ ^
                (2 + (6 / 5 : ℝ) * increment))) ≤ ENNReal.ofReal bound := by
  obtain ⟨reverseConstant, hreverseConstant, hreverse⟩ :=
    exists_cordes_power_reverse_holder_constant matrixBound defect hmatrix hdefect hdefectSmall
  obtain ⟨increment, hincrement, hincrementSmall, hmoments⟩ :=
    StoppingScale.exists_higher_moment_bound_from_square_energy reverseConstant hreverseConstant.le
  refine ⟨increment, hincrement, hincrementSmall, ?_⟩
  intro center innerRadius outerRadius sourceBound energyBound hinner hradii hsourceBound henergyBound
  let lowBudget := 2 * energyBound + 2 * sourceBound ^ 2 * volume.real (ball center outerRadius)
  let massBudget := 1 + volume.real (ball center outerRadius) + lowBudget
  let bound := 2 * (8 * ((4096 / volume.real (ball (0 : SpatialPoint) 1)) * massBudget) /
    (outerRadius - innerRadius) ^ 3) ^ increment * lowBudget
  have hbound : 0 ≤ bound := by dsimp only [bound, lowBudget]; positivity
  refine ⟨bound, hbound, ?_⟩
  intro coefficient function source hfunction hcoefficient hsource hsourceEstimate hclose hentries
    hequation henergy
  have hmagnitude : Continuous (fun point => ‖frobeniusHessian function point‖) :=
    (continuousOn_univ.mp (continuousOn_frobeniusHessian function univ
      (fun _ _ => hfunction.contDiffAt))).norm
  have henergyNorm : (∫ point in ball center outerRadius, ‖frobeniusHessian function point‖ ^ 2) ≤
      energyBound := by simpa only [norm_frobeniusHessian_sq] using henergy
  have hlocalReverse (point : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
      (hcontained : ball point (4 * radius) ⊆ ball center outerRadius) :
      (∫ other in ball point radius,
        ((‖frobeniusHessian function other‖ + sourceBound) ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) ≤
        reverseConstant * volume.real (ball point radius) *
          (⨍ other in ball point (4 * radius),
            (‖frobeniusHessian function other‖ + sourceBound) ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) := by
    have hclosed : closedBall point (2 * radius) ⊆ ball center outerRadius :=
      (closedBall_subset_ball (by linarith)).trans hcontained
    exact hreverse coefficient function source sourceBound hsourceBound hfunction hcoefficient
      point hradius (hsource.mono hclosed)
      (fun other hother => hsourceEstimate other (hclosed hother))
      (fun other hother => hclose other (hclosed hother))
      (fun other hother => hentries other (hclosed hother))
      (fun other hother => hequation other (hclosed hother))
  have hmoment := hmoments (fun point => ‖frobeniusHessian function point‖) hmagnitude
    (fun _ => norm_nonneg _) center innerRadius outerRadius sourceBound energyBound
    hinner hradii hsourceBound henergyBound henergyNorm hlocalReverse
  have hpowerContinuous : Continuous (fun point =>
      ((‖frobeniusHessian function point‖ + sourceBound) ^ (6 / 5 : ℝ)) ^
        ((5 / 3 : ℝ) + increment)) := by
    apply Continuous.rpow_const _ (fun _ => Or.inr (by positivity))
    exact (hmagnitude.add continuous_const).rpow_const (fun _ => Or.inr (by norm_num))
  have hpowerIntegrable : IntegrableOn (fun point =>
      ((‖frobeniusHessian function point‖ + sourceBound) ^ (6 / 5 : ℝ)) ^
        ((5 / 3 : ℝ) + increment)) (ball center innerRadius) :=
    hpowerContinuous.continuousOn.integrableOn_of_subset_isCompact
      (isCompact_closedBall center _) isOpen_ball.measurableSet
      ball_subset_closedBall measure_ball_lt_top.ne
  have hraised : (∫⁻ point in ball center innerRadius,
      ENNReal.ofReal (((‖frobeniusHessian function point‖ + sourceBound) ^ (6 / 5 : ℝ)) ^
        ((5 / 3 : ℝ) + increment))) ≤ ENNReal.ofReal bound := by
    rw [← ofReal_integral_eq_lintegral_ofReal hpowerIntegrable
      (Eventually.of_forall fun _ => Real.rpow_nonneg (by positivity) _)]
    exact ENNReal.ofReal_le_ofReal hmoment
  refine ⟨hraised, ?_⟩
  exact HigherMoment.moment_le_of_raised_envelope (volume.restrict (ball center innerRadius))
    (fun point => ‖frobeniusHessian function point‖) (fun _ => norm_nonneg _)
    sourceBound increment bound hsourceBound hincrement hraised

end JSPPenrose.CompactFlatHessian
