module

public import JSPPenrose.MeanSobolevBall
public import JSPPenrose.CompactSupportRellich
public import JSPPenrose.FrobeniusHessian
public import JSPPenrose.UniformNondivergenceH2
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! An actual affine approximation from the averages of the first derivatives. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.CompactFlatHessian

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal BigOperators Topology
open EllipticPdes.Sobolev EllipticPdes.Regularity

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

private theorem norm_clm_le_sum_abs (linear : SpatialPoint →L[ℝ] ℝ) :
    ‖linear‖ ≤ ∑ index : SpatialIndex, |linear (spatialDirection index)| := by
  apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mp
  rw [CompactSupportRellich.norm_sq_clm_eq_sum_apply_single]
  simpa only [sq_abs, spatialDirection] using
    Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun index : SpatialIndex => |linear (spatialDirection index)|)
      (fun _ _ => abs_nonneg _)

private theorem norm_fderiv_partial_le_frobenius
    (function : SpatialPoint → ℝ) (point : SpatialPoint) (index : SpatialIndex) :
    ‖fderiv ℝ (partialD index function) point‖ ≤ ‖frobeniusHessian function point‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_frobeniusHessian_sq,
    CompactSupportRellich.norm_sq_clm_eq_sum_apply_single]
  change (∑ row : SpatialIndex, (partialD row (partialD index function) point) ^ 2) ≤
    ∑ row : SpatialIndex, ∑ column : SpatialIndex,
      (partialD row (partialD column function) point) ^ 2
  apply Finset.sum_le_sum
  intro row _
  exact Finset.single_le_sum
    (f := fun column : SpatialIndex => (partialD row (partialD column function) point) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ index)

theorem exists_affine_mean_approximation_constants :
    ∃ gradientConstant > (0 : ℝ), ∃ valueConstant > (0 : ℝ),
      ∀ (function : SpatialPoint → ℝ), ContDiff ℝ (⊤ : ℕ∞) function →
      ∀ (center : SpatialPoint) {radius : ℝ}, 0 < radius →
      ∃ (linear : SpatialPoint →L[ℝ] ℝ) (constant : ℝ),
        lpNorm (fderiv ℝ (fun point => function point - (linear point + constant))) 2
            (volume.restrict (ball center (2 * radius))) ≤
          gradientConstant * lpNorm (frobeniusHessian function) (6 / 5)
            (volume.restrict (ball center (4 * radius))) ∧
        lpNorm (fun point => function point - (linear point + constant)) 2
            (volume.restrict (ball center (2 * radius))) ≤
          valueConstant * radius * lpNorm (frobeniusHessian function) (6 / 5)
            (volume.restrict (ball center (4 * radius))) := by
  obtain ⟨sobolev, hsobolev, hs⟩ := exists_mean_sobolev_ball_constant
  obtain ⟨poincare, hpoincare, hp⟩ := exists_mean_poincare_ball_constant
  refine ⟨3 * sobolev, by positivity, 6 * poincare * sobolev, by positivity, ?_⟩
  intro function hfunction center radius hradius
  let derivativeMean : SpatialIndex → ℝ := fun index =>
    ⨍ point in ball center (4 * radius), partialD index function point
  let linear : SpatialPoint →L[ℝ] ℝ :=
    ∑ index : SpatialIndex, derivativeMean index • EuclideanSpace.proj index
  let constant : ℝ := ⨍ point in ball center (2 * radius), function point - linear point
  let residual : SpatialPoint → ℝ := fun point => function point - (linear point + constant)
  have hresidual : ContDiff ℝ (⊤ : ℕ∞) residual :=
    hfunction.sub (linear.contDiff.add contDiff_const)
  have hfrobenius : Continuous (frobeniusHessian function) :=
    continuousOn_univ.mp (continuousOn_frobeniusHessian function univ
      (fun _ _ => hfunction.contDiffAt))
  have hHessianMem : MemLp (frobeniusHessian function) (6 / 5)
      (volume.restrict (ball center (4 * radius))) :=
    continuous_memLp_ball hfrobenius center _ _
  have hlinearBasis (index : SpatialIndex) : linear (spatialDirection index) = derivativeMean index := by
    simp [linear, spatialDirection, EuclideanSpace.coe_proj,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  have hderivative (point : SpatialPoint) :
      fderiv ℝ residual point = fderiv ℝ function point - linear := by
    have haffine : HasFDerivAt (fun value : SpatialPoint => linear value + constant) linear point :=
      linear.hasFDerivAt.add_const constant
    exact (((hfunction.differentiable (by simp)) point).hasFDerivAt.sub haffine).fderiv
  have hcomponent (index : SpatialIndex) (point : SpatialPoint) :
      fderiv ℝ residual point (spatialDirection index) =
        partialD index function point - derivativeMean index := by
    rw [hderivative, ContinuousLinearMap.sub_apply, hlinearBasis]
    rfl
  have hcomponentNorm (index : SpatialIndex) :
      lpNorm (fun point => |partialD index function point - derivativeMean index|) 2
          (volume.restrict (ball center (2 * radius))) ≤
        sobolev * lpNorm (frobeniusHessian function) (6 / 5)
          (volume.restrict (ball center (4 * radius))) := by
    have hpartial : ContDiff ℝ (⊤ : ℕ∞) (partialD index function) := contDiff_partialD hfunction index
    have hbound := hs (partialD index function) hpartial center (radius := 2 * radius) (by positivity)
    have hpointwise := eLpNorm_mono_real
      (hpartial.continuous_fderiv (by simp)).aestronglyMeasurable
      (norm_fderiv_partial_le_frobenius function · index)
      (p := (6 / 5 : ℝ≥0∞)) (μ := volume.restrict (ball center (4 * radius)))
    have hbound' : eLpNorm (fun point => partialD index function point - derivativeMean index) 2
        (volume.restrict (ball center (2 * radius))) ≤
      ENNReal.ofReal sobolev * eLpNorm (fderiv ℝ (partialD index function)) (6 / 5)
        (volume.restrict (ball center (4 * radius))) := by
      simpa only [derivativeMean, show 2 * (2 * radius) = 4 * radius by ring] using hbound
    have hfinal := hbound'.trans (mul_le_mul_right (hpointwise.trans_eq
      (eLpNorm_norm _ hfrobenius.aestronglyMeasurable)) _)
    rw [← ofReal_lpNorm hHessianMem, ← ENNReal.ofReal_mul hsobolev.le] at hfinal
    have hreal := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hsobolev.le lpNorm_nonneg) hfinal
    have habsolute := lpNorm_fun_abs (f := fun point => partialD index function point - derivativeMean index)
      ((hpartial.continuous.sub continuous_const).aestronglyMeasurable)
      (2 : ℝ≥0∞) (μ := volume.restrict (ball center (2 * radius)))
    rw [habsolute]
    exact hreal
  have hsumMem : ∀ index ∈ (Finset.univ : Finset SpatialIndex),
      MemLp (fun point => |partialD index function point - derivativeMean index|) 2
        (volume.restrict (ball center (2 * radius))) := fun index _ =>
    continuous_memLp_ball ((contDiff_partialD hfunction index).continuous.sub continuous_const).abs center _ _
  have hsumBound : lpNorm (fun point => ∑ index : SpatialIndex,
      |partialD index function point - derivativeMean index|) 2
      (volume.restrict (ball center (2 * radius))) ≤
        3 * sobolev * lpNorm (frobeniusHessian function) (6 / 5)
          (volume.restrict (ball center (4 * radius))) := by
    have h := (lpNorm_sum_le hsumMem (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
      (Finset.sum_le_sum fun index _ => hcomponentNorm index)
    rw [show (fun point => ∑ index : SpatialIndex, |partialD index function point - derivativeMean index|) =
      ∑ index : SpatialIndex, (fun point => |partialD index function point - derivativeMean index|) by
        funext point; rw [Finset.sum_apply]]
    simpa only [Finset.sum_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, mul_assoc] using h
  have hgradientBound : lpNorm (fderiv ℝ residual) 2
      (volume.restrict (ball center (2 * radius))) ≤
        3 * sobolev * lpNorm (frobeniusHessian function) (6 / 5)
          (volume.restrict (ball center (4 * radius))) := by
    apply (lpNorm_mono_real (memLp_finsetSum _ hsumMem) ?_).trans hsumBound
    intro point
    simpa only [hcomponent] using norm_clm_le_sum_abs (fderiv ℝ residual point)
  have hpoincareBound := hp (fun point => function point - linear point)
    (hfunction.sub linear.contDiff) center (radius := 2 * radius) (by positivity)
      2 (by norm_num) (by norm_num)
  have hwithoutConstant : fderiv ℝ (fun point => function point - linear point) =
      fderiv ℝ residual := by
    funext point
    have hequal : residual = fun point => (function point - linear point) - constant := by
      funext point
      dsimp only [residual]
      ring
    rw [hequal, fderiv_sub_const]
  rw [hwithoutConstant] at hpoincareBound
  have hgradientMem := continuous_memLp_ball (hresidual.continuous_fderiv (by simp)) center (2 * radius) 2
  rw [← ofReal_lpNorm hgradientMem, ← ENNReal.ofReal_mul (by positivity)] at hpoincareBound
  have hreal := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg hpoincare.le (by positivity)) MeasureTheory.lpNorm_nonneg) hpoincareBound
  refine ⟨linear, constant, hgradientBound, ?_⟩
  change lpNorm residual 2 (volume.restrict (ball center (2 * radius))) ≤ _
  have hvalueBound : lpNorm residual 2 (volume.restrict (ball center (2 * radius))) ≤
      (poincare * (2 * radius)) * lpNorm (fderiv ℝ residual) 2
        (volume.restrict (ball center (2 * radius))) := by
    simpa only [toReal_eLpNorm, residual, constant, sub_add_eq_sub_sub] using hreal
  exact hvalueBound.trans ((mul_le_mul_of_nonneg_left hgradientBound (by positivity)).trans_eq (by ring))

end JSPPenrose.CompactFlatHessian
