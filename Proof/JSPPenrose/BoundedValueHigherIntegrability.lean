module

public import JSPPenrose.CordesBoundedHessianEnergy
public import JSPPenrose.UniformCordesGehring
public import JSPPenrose.AxialPrincipalBounds

/-! Uniform higher Hessian moments follow from bounded values and the actual principal equation. -/

@[expose] public section

noncomputable section

namespace JSPPenrose.CompactFlatHessian

open Filter MeasureTheory Metric Set
open scoped ENNReal BigOperators

theorem exists_cordes_higher_moment_from_value_bound
    (matrixBound defect : ℝ) (hmatrix : 0 ≤ matrixBound)
    (hdefect : 0 ≤ defect) (hdefectSmall : defect < 1) :
    ∃ increment : ℝ, 0 < increment ∧ increment ≤ 1 / 3 ∧
      ∀ (center : SpatialPoint) (innerRadius outerRadius amplitude sourceBound : ℝ),
        0 ≤ innerRadius → innerRadius < outerRadius →
        0 ≤ amplitude → 0 ≤ sourceBound →
        ∃ bound : ℝ, 0 ≤ bound ∧
          ∀ (coefficient : TensorField) (function source : SpatialPoint → ℝ),
            ContDiff ℝ (⊤ : ℕ∞) function →
            (∀ row column, AEStronglyMeasurable (fun point => coefficient point row column) volume) →
            ContinuousOn source (closedBall center outerRadius) →
            (∀ point ∈ closedBall center outerRadius, |function point| ≤ amplitude) →
            (∀ point ∈ closedBall center outerRadius, |source point| ≤ sourceBound) →
            (∀ point ∈ closedBall center outerRadius,
              (∑ row : SpatialIndex, ∑ column : SpatialIndex,
                (coefficient point row column - (1 : CovariantTensor) row column) ^ 2) ≤ defect ^ 2) →
            (∀ point ∈ closedBall center outerRadius, ∀ row column,
              |coefficient point row column| ≤ matrixBound) →
            (∀ point ∈ closedBall center outerRadius, principalValue coefficient function point = source point) →
            (∫⁻ point in ball center innerRadius,
              ENNReal.ofReal (((‖frobeniusHessian function point‖ + sourceBound) ^ (6 / 5 : ℝ)) ^
                ((5 / 3 : ℝ) + increment))) ≤ ENNReal.ofReal bound ∧
            (∫⁻ point in ball center innerRadius,
              ENNReal.ofReal (‖frobeniusHessian function point‖ ^
                (2 + (6 / 5 : ℝ) * increment))) ≤ ENNReal.ofReal bound := by
  obtain ⟨energyConstant, henergyConstant, henergy⟩ :=
    exists_cordes_hessian_energy_from_value_bound matrixBound defect hmatrix hdefect hdefectSmall
  obtain ⟨increment, hincrement, hincrementUpper, hhigher⟩ :=
    exists_uniform_cordes_hessian_higher_moment matrixBound defect hmatrix hdefect hdefectSmall
  refine ⟨increment, hincrement, hincrementUpper, ?_⟩
  intro center innerRadius outerRadius amplitude sourceBound hinner hradii hamplitude hsourceBound
  let middle := (innerRadius + outerRadius) / 2
  let energyBound := energyConstant * volume.real (closedBall center outerRadius) *
    (sourceBound ^ 2 + amplitude ^ 2 / (outerRadius - middle) ^ 4)
  have hmiddleLower : innerRadius < middle := by dsimp only [middle]; linarith
  have hmiddleUpper : middle < outerRadius := by dsimp only [middle]; linarith
  have hmiddleNonnegative : 0 ≤ middle := hinner.trans hmiddleLower.le
  have henergyBound : 0 ≤ energyBound := by dsimp only [energyBound]; positivity
  obtain ⟨bound, hbound, hestimate⟩ := hhigher center innerRadius middle sourceBound energyBound
    hinner hmiddleLower hsourceBound henergyBound
  refine ⟨bound, hbound, ?_⟩
  intro coefficient function source hfunction hcoefficient hsource hvalue hsourceEstimate
    hclose hentries hequation
  have hclosedEnergy : (∫ point in closedBall center middle, hessianSquare function point) ≤
      energyBound := henergy coefficient function source center middle outerRadius amplitude sourceBound
        hmiddleNonnegative hmiddleUpper hamplitude hsourceBound hfunction hcoefficient hsource
        hvalue hsourceEstimate hclose hentries hequation
  have hcontinuous : Continuous (hessianSquare function) := by
    have h := (continuousOn_univ.mp (continuousOn_frobeniusHessian function univ
      (fun _ _ => hfunction.contDiffAt))).norm.pow 2
    change Continuous (fun y => ‖frobeniusHessian function y‖ ^ 2) at h
    simpa only [norm_frobeniusHessian_sq] using h
  have hopenEnergy : (∫ point in ball center middle, hessianSquare function point) ≤ energyBound :=
    (setIntegral_mono_set
      (hcontinuous.continuousOn.integrableOn_compact (isCompact_closedBall center middle))
      (Eventually.of_forall fun point => hessianSquare_nonnegative function point)
      (Eventually.of_forall fun _ hpoint => ball_subset_closedBall hpoint)).trans hclosedEnergy
  have hsubset : ball center middle ⊆ closedBall center outerRadius :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hmiddleUpper.le)
  exact hestimate coefficient function source hfunction hcoefficient (hsource.mono hsubset)
    (fun point hpoint => hsourceEstimate point (hsubset hpoint))
    (fun point hpoint => hclose point (hsubset hpoint))
    (fun point hpoint => hentries point (hsubset hpoint))
    (fun point hpoint => hequation point (hsubset hpoint)) hopenEnergy

theorem exists_axial_higher_moment_from_value_bound
    (lower : ℝ) (hlower : 0 < lower) (hlowerUpper : lower ≤ 1) :
    ∃ increment : ℝ, 0 < increment ∧ increment ≤ 1 / 3 ∧
      ∀ (center : SpatialPoint) (innerRadius outerRadius amplitude sourceBound : ℝ),
        0 ≤ innerRadius → innerRadius < outerRadius →
        0 ≤ amplitude → 0 ≤ sourceBound →
        ∃ bound : ℝ, 0 ≤ bound ∧
          ∀ (coefficient : SpatialPoint → ℝ) (axis : SpatialPoint → SpatialPoint)
            (function source : SpatialPoint → ℝ),
            ContDiff ℝ (⊤ : ℕ∞) function →
            AEStronglyMeasurable coefficient volume →
            (∀ index, AEStronglyMeasurable (fun point => axis point index) volume) →
            ContinuousOn source (closedBall center outerRadius) →
            (∀ point ∈ closedBall center outerRadius, |function point| ≤ amplitude) →
            (∀ point ∈ closedBall center outerRadius, lower ≤ coefficient point ∧ coefficient point ≤ 1) →
            (∀ point ∈ closedBall center outerRadius, ‖axis point‖ ≤ 1) →
            (∀ point ∈ closedBall center outerRadius, |source point| ≤ sourceBound) →
            (∀ point ∈ closedBall center outerRadius,
              principalValue (fun other => axialPrincipalMatrix (coefficient other) (axis other))
                function point = source point) →
            (∫⁻ point in ball center innerRadius,
              ENNReal.ofReal (((‖frobeniusHessian function point‖ + sourceBound) ^ (6 / 5 : ℝ)) ^
                ((5 / 3 : ℝ) + increment))) ≤ ENNReal.ofReal bound ∧
            (∫⁻ point in ball center innerRadius,
              ENNReal.ofReal (‖frobeniusHessian function point‖ ^
                (2 + (6 / 5 : ℝ) * increment))) ≤ ENNReal.ofReal bound := by
  obtain ⟨increment, hincrement, hincrementUpper, huniform⟩ :=
    exists_cordes_higher_moment_from_value_bound 2 (1 - lower) (by norm_num)
      (sub_nonneg.mpr hlowerUpper) (by linarith)
  refine ⟨increment, hincrement, hincrementUpper, ?_⟩
  intro center innerRadius outerRadius amplitude sourceBound hinner hradii hamplitude hsourceBound
  obtain ⟨bound, hbound, hestimate⟩ := huniform center innerRadius outerRadius amplitude sourceBound
    hinner hradii hamplitude hsourceBound
  refine ⟨bound, hbound, ?_⟩
  intro coefficient axis function source hfunction hcoefficient haxisMeasurable hsource hvalue hrange
    haxis hsourceEstimate hequation
  have hmatrixMeasurable (row column : SpatialIndex) : AEStronglyMeasurable
      (fun point => axialPrincipalMatrix (coefficient point) (axis point) row column) volume := by
    have hweight : AEStronglyMeasurable (fun point => 1 - coefficient point) volume :=
      aestronglyMeasurable_const.sub hcoefficient
    have hentry : AEStronglyMeasurable (fun point => (1 : CovariantTensor) row column -
        (1 - coefficient point) * (axis point row * axis point column)) volume :=
      aestronglyMeasurable_const.sub
        (hweight.mul ((haxisMeasurable row).mul (haxisMeasurable column)))
    simpa only [axialPrincipalMatrix, axialProjection, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul] using hentry
  exact hestimate (fun point => axialPrincipalMatrix (coefficient point) (axis point)) function source
    hfunction hmatrixMeasurable hsource hvalue hsourceEstimate
    (fun point hpoint => axial_principal_defect_le (coefficient point) lower
      (hrange point hpoint).1 (hrange point hpoint).2 (axis point) (haxis point hpoint))
    (fun point hpoint row column => axial_principal_entry_abs_le_two (coefficient point)
      (hlower.le.trans (hrange point hpoint).1) (hrange point hpoint).2
      (axis point) (haxis point hpoint) row column)
    hequation

end JSPPenrose.CompactFlatHessian
