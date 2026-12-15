module

public import JSPPenrose.MeanAffineApproximation
public import JSPPenrose.LocalCordesL2
public import JSPPenrose.ScaledSecondOrderCutoff
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A reverse-Holder energy estimate from the actual local Cordes equation. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.CompactFlatHessian

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

private theorem ball_restrict_eq_closedBall (center : SpatialPoint) (radius : ℝ) :
    volume.restrict (ball center radius) = volume.restrict (closedBall center radius) := by
  apply Measure.restrict_congr_set
  apply ae_eq_of_subset_of_measure_ge ball_subset_closedBall
    (le_of_eq (Measure.addHaar_closedBall_eq_addHaar_ball volume center radius))
    measurableSet_ball.nullMeasurableSet
  exact measure_closedBall_lt_top.ne

private theorem continuous_memLp_ball
    {F : Type*} [NormedAddCommGroup F] {function : SpatialPoint → F}
    (hfunction : Continuous function) (center : SpatialPoint) (radius : ℝ) (exponent : ℝ≥0∞) :
    MemLp function exponent (volume.restrict (ball center radius)) := by
  letI : IsFiniteMeasure (volume.restrict (ball center radius)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨bound, hbound⟩ := (isCompact_closedBall center radius).exists_bound_of_continuousOn
    hfunction.continuousOn
  exact MemLp.of_bound hfunction.aestronglyMeasurable bound
    ((ae_restrict_mem measurableSet_ball).mono fun point hpoint =>
      hbound point (ball_subset_closedBall hpoint))

private theorem integral_norm_sq_eq_lpNorm_sq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {function : SpatialPoint → F} {region : Set SpatialPoint}
    (hfunction : MemLp function 2 (volume.restrict region)) :
    (∫ point in region, ‖function point‖ ^ 2) =
      lpNorm function 2 (volume.restrict region) ^ 2 := by
  have hnorm : ‖hfunction.toLp function‖ = lpNorm function 2 (volume.restrict region) :=
    Lp.norm_toLp function hfunction
  rw [← hnorm]
  conv_rhs => rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hfunction.coeFn_toLp] with point hpoint
  rw [hpoint, real_inner_self_eq_norm_sq]

theorem exists_local_cordes_reverse_holder_constant
    (matrixBound : ℝ) (hmatrix : 0 ≤ matrixBound) :
    ∃ constant > (0 : ℝ),
      ∀ (coefficient : TensorField) (function source : SpatialPoint → ℝ)
        (center : SpatialPoint) (radius defect : ℝ),
      0 < radius → 0 ≤ defect → defect < 1 →
      ContDiff ℝ (⊤ : ℕ∞) function →
      (∀ row column, AEStronglyMeasurable (fun point => coefficient point row column) volume) →
      ContinuousOn source (closedBall center (2 * radius)) →
      (∀ point ∈ closedBall center (2 * radius),
        (∑ row : SpatialIndex, ∑ column : SpatialIndex,
          (coefficient point row column - (1 : CovariantTensor) row column) ^ 2) ≤ defect ^ 2) →
      (∀ point ∈ closedBall center (2 * radius), ∀ row column,
        |coefficient point row column| ≤ matrixBound) →
      (∀ point ∈ closedBall center (2 * radius), principalValue coefficient function point = source point) →
      (1 - defect) ^ 2 * (∫ point in ball center radius, hessianSquare function point) ≤
        constant * ((∫ point in ball center (2 * radius), source point ^ 2) +
          (radius ^ 2)⁻¹ * lpNorm (frobeniusHessian function) (6 / 5)
            (volume.restrict (ball center (4 * radius))) ^ 2) := by
  obtain ⟨cutoffConstant, hcutoffConstant, hcutoffExists⟩ := exists_scaled_second_order_cutoff
  obtain ⟨gradientConstant, hgradientConstant, valueConstant, hvalueConstant, haffine⟩ :=
    exists_affine_mean_approximation_constants
  let sourceWeight := 4 * cutoffConstant ^ 2
  let hessianWeight := 1296 * matrixBound ^ 2 * cutoffConstant ^ 2 * gradientConstant ^ 2 +
    324 * matrixBound ^ 2 * cutoffConstant ^ 2 * valueConstant ^ 2
  refine ⟨sourceWeight + hessianWeight + 1, by dsimp only [sourceWeight, hessianWeight]; positivity, ?_⟩
  intro coefficient function source center radius defect hradius hdefect hdefectSmall
    hfunction hcoefficient hsource hclose hentries hequation
  obtain ⟨cutoff, hcutoff, hsupport, hsupportEq, hone, hcutoffValue, hcutoffFirst, hcutoffSecond⟩ :=
    hcutoffExists center radius hradius
  obtain ⟨linear, affineConstant, hgradient, hvalue⟩ := haffine function hfunction center hradius
  let residual := fun point => function point - (linear point + affineConstant)
  let hessianNorm := lpNorm (frobeniusHessian function) (6 / 5)
    (volume.restrict (ball center (4 * radius)))
  have hresidual : ContDiff ℝ (⊤ : ℕ∞) residual :=
    hfunction.sub (linear.contDiff.add contDiff_const)
  have hgradientMem : MemLp (gradient residual) 2 (volume.restrict (ball center (2 * radius))) := by
    have hcontinuous : Continuous (gradient residual) :=
      (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp
        (hresidual.continuous_fderiv (by simp))
    exact continuous_memLp_ball hcontinuous center _ _
  have hresidualMem := continuous_memLp_ball hresidual.continuous center (2 * radius) 2
  have hgradientNorm : lpNorm (gradient residual) 2 (volume.restrict (ball center (2 * radius))) =
      lpNorm (fderiv ℝ residual) 2 (volume.restrict (ball center (2 * radius))) := by
    rw [← lpNorm_norm hgradientMem.aestronglyMeasurable,
      ← lpNorm_norm (hresidual.continuous_fderiv (by simp)).aestronglyMeasurable]
    congr 1
    funext point
    exact (norm_fderiv_eq_norm_gradient residual point).symm
  have hgradientEnergy : (∫ point in closedBall center (2 * radius), ‖gradient residual point‖ ^ 2) ≤
      gradientConstant ^ 2 * hessianNorm ^ 2 := by
    rw [← ball_restrict_eq_closedBall, integral_norm_sq_eq_lpNorm_sq hgradientMem, hgradientNorm]
    exact ((sq_le_sq₀ lpNorm_nonneg (mul_nonneg hgradientConstant.le lpNorm_nonneg)).mpr hgradient).trans_eq (mul_pow _ _ _)
  have hvalueEnergy : (∫ point in closedBall center (2 * radius), residual point ^ 2) ≤
      valueConstant ^ 2 * radius ^ 2 * hessianNorm ^ 2 := by
    rw [← ball_restrict_eq_closedBall]
    have hidentity : (∫ point in ball center (2 * radius), residual point ^ 2) =
        lpNorm residual 2 (volume.restrict (ball center (2 * radius))) ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using integral_norm_sq_eq_lpNorm_sq hresidualMem
    rw [hidentity]
    have hsquare := (sq_le_sq₀ lpNorm_nonneg (mul_nonneg (mul_nonneg hvalueConstant.le hradius.le) lpNorm_nonneg)).mpr hvalue
    exact hsquare.trans_eq (by dsimp only [hessianNorm]; ring)
  have hlocal := local_affine_residual_hessian_energy coefficient cutoff function source linear affineConstant
    hcutoff hsupport (fun _ _ => hfunction.contDiffAt) hcoefficient (hsupportEq.symm ▸ hsource)
    (closedBall center radius) isClosed_closedBall.measurableSet
    (by rw [hsupportEq]; exact closedBall_subset_closedBall (by linarith)) hone
    matrixBound cutoffConstant (cutoffConstant / radius) (cutoffConstant / radius ^ 2)
    hmatrix hcutoffConstant (div_nonneg hcutoffConstant hradius.le)
    (div_nonneg hcutoffConstant (sq_nonneg _)) defect hdefect hdefectSmall
    (fun point hpoint => hclose point (hsupportEq ▸ hpoint))
    (fun point hpoint => hentries point (hsupportEq ▸ hpoint))
    hcutoffValue hcutoffFirst hcutoffSecond (fun point hpoint => hequation point (hsupportEq ▸ hpoint))
  rw [hsupportEq] at hlocal
  have hraw := hlocal.trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgradientEnergy (by positivity)))
    (mul_le_mul_of_nonneg_left hvalueEnergy (by positivity)))
  have hscaled :
      1296 * matrixBound ^ 2 * (cutoffConstant / radius) ^ 2 *
          (gradientConstant ^ 2 * hessianNorm ^ 2) +
        324 * matrixBound ^ 2 * (cutoffConstant / radius ^ 2) ^ 2 *
          (valueConstant ^ 2 * radius ^ 2 * hessianNorm ^ 2) =
      hessianWeight * ((radius ^ 2)⁻¹ * hessianNorm ^ 2) := by
    dsimp only [hessianWeight]
    field_simp [hradius.ne']
    <;> ring
  have hsourceNonnegative : 0 ≤ ∫ point in closedBall center (2 * radius), source point ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hlast : sourceWeight * (∫ point in closedBall center (2 * radius), source point ^ 2) +
      hessianWeight * ((radius ^ 2)⁻¹ * hessianNorm ^ 2) ≤
      (sourceWeight + hessianWeight + 1) *
        ((∫ point in closedBall center (2 * radius), source point ^ 2) + (radius ^ 2)⁻¹ * hessianNorm ^ 2) := by
    have hsourceWeight : 0 ≤ sourceWeight := by dsimp only [sourceWeight]; positivity
    have hhessianWeight : 0 ≤ hessianWeight := by dsimp only [hessianWeight]; positivity
    have hproduct : 0 ≤ (radius ^ 2)⁻¹ * hessianNorm ^ 2 := by positivity
    have hsourceLe : sourceWeight ≤ sourceWeight + hessianWeight + 1 := by linarith
    have hhessianLe : hessianWeight ≤ sourceWeight + hessianWeight + 1 := by linarith
    calc
      _ ≤ (sourceWeight + hessianWeight + 1) *
          (∫ point in closedBall center (2 * radius), source point ^ 2) +
          (sourceWeight + hessianWeight + 1) * ((radius ^ 2)⁻¹ * hessianNorm ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right hsourceLe hsourceNonnegative)
          (mul_le_mul_of_nonneg_right hhessianLe hproduct)
      _ = _ := by ring
  rw [← ball_restrict_eq_closedBall center radius] at hraw
  have hfinal := hraw.trans (by
    calc
      _ = sourceWeight * (∫ point in closedBall center (2 * radius), source point ^ 2) +
          hessianWeight * ((radius ^ 2)⁻¹ * hessianNorm ^ 2) := by
        dsimp only [sourceWeight]
        linarith only [hscaled]
      _ ≤ _ := hlast)
  simpa only [← ball_restrict_eq_closedBall, hessianNorm] using hfinal

end JSPPenrose.CompactFlatHessian
