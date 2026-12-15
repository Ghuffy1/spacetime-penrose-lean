module

public import JSPPenrose.CordesBoundedEnergyStep
public import JSPPenrose.GeometricAbsorption

/-! Interior Hessian square energy from the actual Cordes equation and bounded scalar data. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.CompactFlatHessian

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff BigOperators

theorem exists_cordes_hessian_energy_from_value_bound
    (matrixBound defect : ℝ) (hmatrix : 0 ≤ matrixBound)
    (hdefect : 0 ≤ defect) (hdefectSmall : defect < 1) :
    ∃ constant > (0 : ℝ), ∀ (coefficient : TensorField)
      (function source : SpatialPoint → ℝ) (center : SpatialPoint)
      (inner outer amplitude sourceBound : ℝ),
      0 ≤ inner → inner < outer → 0 ≤ amplitude → 0 ≤ sourceBound →
      ContDiff ℝ (⊤ : ℕ∞) function →
      (∀ row column, AEStronglyMeasurable (fun point => coefficient point row column) volume) →
      ContinuousOn source (closedBall center outer) →
      (∀ point ∈ closedBall center outer, |function point| ≤ amplitude) →
      (∀ point ∈ closedBall center outer, |source point| ≤ sourceBound) →
      (∀ point ∈ closedBall center outer,
        (∑ row : SpatialIndex, ∑ column : SpatialIndex,
          (coefficient point row column - (1 : CovariantTensor) row column) ^ 2) ≤ defect ^ 2) →
      (∀ point ∈ closedBall center outer, ∀ row column, |coefficient point row column| ≤ matrixBound) →
      (∀ point ∈ closedBall center outer, principalValue coefficient function point = source point) →
      (∫ point in closedBall center inner, hessianSquare function point) ≤
        constant * volume.real (closedBall center outer) *
          (sourceBound ^ 2 + amplitude ^ 2 / (outer - inner) ^ 4) := by
  obtain ⟨stepConstant, hstepConstant, hstep⟩ :=
    exists_bounded_cordes_energy_step matrixBound defect hmatrix hdefect hdefectSmall
  refine ⟨32 * stepConstant, by positivity, ?_⟩
  intro coefficient function source center inner outer amplitude sourceBound hinner hradii
    hamplitude hsourceBound hfunction hcoefficient hsource hvalue hsourceEstimate hclose hentries hequation
  let distance := outer - inner
  let radii : ℕ → ℝ := fun index => outer - distance / (2 : ℝ) ^ index
  let energy : ℕ → ℝ := fun index => ∫ point in closedBall center (radii index),
    hessianSquare function point
  let maximum := ∫ point in closedBall center outer, hessianSquare function point
  let forcingCoefficient := stepConstant * volume.real (closedBall center outer) *
    (sourceBound ^ 2 + 16 * amplitude ^ 2 / distance ^ 4)
  have hdistance : 0 < distance := sub_pos.mpr hradii
  have hpowers (index : ℕ) : 0 < (2 : ℝ) ^ index := pow_pos (by norm_num) index
  have hradiusLower (index : ℕ) : inner ≤ radii index := by
    have hone : 1 ≤ (2 : ℝ) ^ index := one_le_pow₀ (by norm_num)
    have hdivide : distance / (2 : ℝ) ^ index ≤ distance :=
      div_le_self hdistance.le hone
    dsimp only [radii, distance] at *
    linarith
  have hradiusUpper (index : ℕ) : radii index ≤ outer := by
    dsimp only [radii]
    exact sub_le_self _ (div_nonneg hdistance.le (hpowers index).le)
  have hradiusGap (index : ℕ) : radii (index + 1) - radii index = distance / (2 * (2 : ℝ) ^ index) := by
    dsimp only [radii]
    rw [pow_succ]
    field_simp [(hpowers index).ne']
    ring
  have hradiusStep (index : ℕ) : radii index < radii (index + 1) := by
    have hpositive : 0 < radii (index + 1) - radii index := by
      rw [hradiusGap]
      positivity
    linarith
  have hcontinuous : Continuous (hessianSquare function) := by
    have h := (continuousOn_univ.mp (continuousOn_frobeniusHessian function univ
      (fun _ _ => hfunction.contDiffAt))).norm.pow 2
    change Continuous (fun y => ‖frobeniusHessian function y‖^2) at h
    simpa only [norm_frobeniusHessian_sq] using h
  have hmaximum : 0 ≤ maximum :=
    integral_nonneg fun point => hessianSquare_nonnegative function point
  have hbounded (index : ℕ) : energy index ≤ maximum :=
    setIntegral_mono_set (hcontinuous.continuousOn.integrableOn_compact (isCompact_closedBall center outer))
      (Eventually.of_forall fun point => hessianSquare_nonnegative function point)
      (Eventually.of_forall fun _ hpoint => closedBall_subset_closedBall (hradiusUpper index) hpoint)
  have hforcing (index : ℕ) :
      stepConstant * volume.real (closedBall center outer) *
        (sourceBound ^ 2 + amplitude ^ 2 / (radii (index + 1) - radii index) ^ 4) ≤
      forcingCoefficient * (16 : ℝ) ^ index := by
    have hpower : ((2 : ℝ) ^ index) ^ 4 = (16 : ℝ) ^ index := by
      rw [← pow_mul, Nat.mul_comm index 4, pow_mul]
      norm_num
    have hidentity : amplitude ^ 2 / (radii (index + 1) - radii index) ^ 4 =
        (16 * amplitude ^ 2 / distance ^ 4) * (16 : ℝ) ^ index := by
      rw [hradiusGap, div_pow, mul_pow, hpower]
      norm_num only
      field_simp [hdistance.ne', pow_ne_zero index (by norm_num : (16 : ℝ) ≠ 0)]
    have hone : 1 ≤ (16 : ℝ) ^ index := one_le_pow₀ (by norm_num)
    have hsourceGrowth := mul_le_mul_of_nonneg_left hone (sq_nonneg sourceBound)
    have hpositive : 0 ≤ stepConstant * volume.real (closedBall center outer) := by positivity
    have h := mul_le_mul_of_nonneg_left hsourceGrowth hpositive
    rw [hidentity]
    dsimp only [forcingCoefficient]
    nlinarith only [h]
  have hrecurrence (index : ℕ) : energy index ≤ (1 / 32 : ℝ) * energy (index + 1) +
      forcingCoefficient * (16 : ℝ) ^ index := by
    have h := hstep coefficient function source center (radii index) (radii (index + 1)) outer
      amplitude sourceBound (hinner.trans (hradiusLower index)) (hradiusStep index)
      (hradiusUpper (index + 1)) hamplitude hsourceBound hfunction hcoefficient hsource
      hvalue hsourceEstimate hclose hentries hequation
    exact h.trans (add_le_add le_rfl (hforcing index))
  have habsorbed := GeometricAbsorption.first_value_le_geometric_forcing energy forcingCoefficient
    (1 / 32) 16 maximum (by dsimp only [forcingCoefficient]; positivity) (by norm_num)
    (by norm_num) (by norm_num) hmaximum hbounded hrecurrence
  have hzero : radii 0 = inner := by dsimp only [radii, distance]; ring
  change (∫ point in closedBall center (radii 0), hessianSquare function point) ≤ _ at habsorbed
  rw [hzero] at habsorbed
  have hsourceWeight : sourceBound ^ 2 ≤ 16 * sourceBound ^ 2 := by nlinarith [sq_nonneg sourceBound]
  have hpositive : 0 ≤ stepConstant * volume.real (closedBall center outer) := by positivity
  have hlast := mul_le_mul_of_nonneg_left hsourceWeight hpositive
  apply habsorbed.trans
  dsimp only [forcingCoefficient]
  norm_num only
  have hcommon := add_le_add
    (mul_le_mul_of_nonneg_left hlast (by norm_num : (0 : ℝ) ≤ 2))
    (le_refl (32 * stepConstant * volume.real (closedBall center outer) * amplitude ^ 2 / distance ^ 4))
  convert hcommon using 1 <;> ring

end JSPPenrose.CompactFlatHessian
