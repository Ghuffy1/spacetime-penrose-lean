module

public import JSPPenrose.ConstantHarmonicHessianHolder
public import PoissonPorts.GradientRescaling

/-! Two constant-coefficient energy estimates control the Hessian for every uniformly elliptic matrix. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem exists_uniform_spd_harmonic_gradient_energy_scaled
    (ellipticity matrixBound : ℝ) (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound) :
    ∃ constant ≥ (0 : ℝ), ∀ (matrix : CovariantTensor) (function : SpatialPoint → ℝ),
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        inner ℝ (Elliptic.matrixCLM matrix vector) vector) →
      ‖Elliptic.matrixCLM matrix‖ ≤ matrixBound →
      ∀ (center : SpatialPoint) (scale : ℝ), 0 < scale →
      (∀ point ∈ closedBall center (scale * 2), ContDiffAt ℝ 2 function point) →
      (∀ point ∈ closedBall center (scale * 2),
        principalValue (fun _ => matrix) function point = 0) →
      (∫ point in closedBall center (scale * (7 / 4)), ‖gradient function point‖ ^ 2) ≤
        (constant / scale ^ 2) * (∫ point in closedBall center (scale * 2), function point ^ 2) := by
  obtain ⟨constant, hconstant, henergy⟩ :=
    exists_uniform_constant_harmonic_gradient_energy ellipticity matrixBound hellipticity hmatrixBound
  refine ⟨constant, hconstant, ?_⟩
  intro matrix function hcoercive hoperator center scale hscale hsmooth hequation
  have hmap (radius : ℝ) (point : SpatialPoint)
      (hpoint : point ∈ closedBall (0 : SpatialPoint) radius) :
      center + scale • point ∈ closedBall center (scale * radius) := by
    rw [← image_closedBall_affine_rescale center hscale radius]
    exact mem_image_of_mem _ hpoint
  have hscaled := henergy matrix (gradientRescale function center scale) hcoercive hoperator
    (fun point hpoint => gradientRescale_contDiffAt function center scale point
      (hsmooth _ (hmap 2 point hpoint)))
    (fun point hpoint => by
      rw [gradientRescale_principal matrix function center hscale point
        (hsmooth _ (hmap 2 point hpoint)), hequation _ (hmap 2 point hpoint), mul_zero])
  have hgradientIntegral :
      (∫ point in closedBall (0 : SpatialPoint) (7 / 4),
        ‖gradient (gradientRescale function center scale) point‖ ^ 2) =
      (scale ^ 3)⁻¹ *
        (∫ point in closedBall center (scale * (7 / 4)), ‖gradient function point‖ ^ 2) := by
    simp only [gradientRescale_gradient function center hscale]
    simpa only [smul_eq_mul] using integral_closedBall_affine_rescale
      (fun point => ‖gradient function point‖ ^ 2) center hscale (7 / 4)
  have hvalueIntegral :
      (∫ point in closedBall (0 : SpatialPoint) 2, gradientRescale function center scale point ^ 2) =
      ((scale ^ 2)⁻¹ * (scale ^ 3)⁻¹) *
        (∫ point in closedBall center (scale * 2), function point ^ 2) := by
    simp only [gradientRescale, mul_pow, inv_pow, integral_const_mul]
    rw [show (∫ point in closedBall (0 : SpatialPoint) 2, function (center + scale • point) ^ 2) =
      (scale ^ 3)⁻¹ * (∫ point in closedBall center (scale * 2), function point ^ 2) by
        simpa only [smul_eq_mul] using integral_closedBall_affine_rescale
          (fun point => function point ^ 2) center hscale 2]
    ring
  rw [hgradientIntegral, hvalueIntegral] at hscaled
  apply (mul_le_mul_iff_right₀ (inv_pos.mpr (pow_pos hscale 3))).mp
  calc
    _ ≤ constant * (((scale ^ 2)⁻¹ * (scale ^ 3)⁻¹) *
        (∫ point in closedBall center (scale * 2), function point ^ 2)) := hscaled
    _ = _ := by simp only [div_eq_mul_inv]; ring

theorem exists_uniform_spd_harmonic_hessian_energy
    (ellipticity matrixBound : ℝ) (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound) :
    ∃ gradientConstant ≥ (0 : ℝ), ∃ hessianConstant ≥ (0 : ℝ),
      ∀ (matrix : CovariantTensor) (function : SpatialPoint → ℝ),
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        inner ℝ (Elliptic.matrixCLM matrix vector) vector) →
      ‖Elliptic.matrixCLM matrix‖ ≤ matrixBound →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ (⊤ : ℕ∞) function point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        principalValue (fun _ => matrix) function point = 0) →
      (∫ point in closedBall (0 : SpatialPoint) (7 / 4), ‖gradient function point‖ ^ 2) ≤
        gradientConstant * (∫ point in closedBall (0 : SpatialPoint) 2, function point ^ 2) ∧
      (∫ point in closedBall (0 : SpatialPoint) (3 / 2), hessianSquare function point) ≤
        hessianConstant * (∫ point in closedBall (0 : SpatialPoint) 2, function point ^ 2) := by
  obtain ⟨gradientConstant, hgradientConstant, hgradient⟩ :=
    exists_uniform_constant_harmonic_gradient_energy ellipticity matrixBound hellipticity hmatrixBound
  obtain ⟨derivativeConstant, hderivativeConstant, hderivative⟩ :=
    exists_uniform_spd_harmonic_gradient_energy_scaled ellipticity matrixBound hellipticity hmatrixBound
  let hessianConstant := (derivativeConstant / (7 / 8 : ℝ) ^ 2) * gradientConstant
  refine ⟨gradientConstant, hgradientConstant, hessianConstant, by dsimp [hessianConstant]; positivity, ?_⟩
  intro matrix function hcoercive hoperator hsmooth hequation
  have hfirst := hgradient matrix function hcoercive hoperator
    (fun point hpoint => (hsmooth point hpoint).of_le (by simp)) hequation
  have hpartialSmooth (index : SpatialIndex) (point : SpatialPoint)
      (hpoint : point ∈ closedBall (0 : SpatialPoint) (7 / 4)) :
      ContDiffAt ℝ (⊤ : ℕ∞) (partialD index function) point :=
    ((hsmooth point (closedBall_subset_closedBall (by norm_num) hpoint)).fderiv_right
      (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
  have hpartialEquation (index : SpatialIndex) :
      ∀ point ∈ closedBall (0 : SpatialPoint) (7 / 4),
        principalValue (fun _ => matrix) (partialD index function) point = 0 := by
    intro point hpoint
    exact constant_principal_partial_harmonic matrix function 0 isOpen_ball
      (fun point hpoint => (hsmooth point (ball_subset_closedBall hpoint)).contDiffWithinAt)
      (fun point hpoint => hequation point (ball_subset_closedBall hpoint)) index point
      (closedBall_subset_ball (by norm_num : (7 / 4 : ℝ) < 2) hpoint)
  have hcomponent (index : SpatialIndex) :
      (∫ point in closedBall (0 : SpatialPoint) (3 / 2), ‖gradient (partialD index function) point‖ ^ 2) ≤
        (derivativeConstant / (7 / 8 : ℝ) ^ 2) *
          (∫ point in closedBall (0 : SpatialPoint) (7 / 4), partialD index function point ^ 2) := by
    have h := hderivative matrix (partialD index function) hcoercive hoperator 0 (7 / 8) (by norm_num)
      (fun point hpoint => (hpartialSmooth index point (by
        simpa only [show (7 / 8 : ℝ) * 2 = 7 / 4 by norm_num] using hpoint)).of_le (by simp))
      (fun point hpoint => hpartialEquation index point (by
        simpa only [show (7 / 8 : ℝ) * 2 = 7 / 4 by norm_num] using hpoint))
    have hnonnegative : ∀ point : SpatialPoint, 0 ≤ ‖gradient (partialD index function) point‖ ^ 2 :=
      fun _ => sq_nonneg _
    have hintegrable : IntegrableOn (fun point => ‖gradient (partialD index function) point‖ ^ 2)
        (closedBall (0 : SpatialPoint) ((7 / 8) * (7 / 4))) volume := by
      apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
      intro point hpoint
      have hpoint' : point ∈ closedBall (0 : SpatialPoint) (7 / 4) :=
        closedBall_subset_closedBall (by norm_num) hpoint
      exact ((coordinate_gradient_contDiffAt_one
        ((hpartialSmooth index point hpoint').of_le (by simp))).continuousAt.norm.pow 2).continuousWithinAt
    have hrestrict := setIntegral_mono_set hintegrable (Eventually.of_forall hnonnegative)
      (Eventually.of_forall (closedBall_subset_closedBall
        (by norm_num : (3 / 2 : ℝ) ≤ (7 / 8) * (7 / 4))))
    exact hrestrict.trans (by simpa only [show (7 / 8 : ℝ) * 2 = 7 / 4 by norm_num] using h)
  have hsum := Finset.sum_le_sum fun index (_ : index ∈ (Finset.univ : Finset SpatialIndex)) =>
    hcomponent index
  have hgradientIntegrable (index : SpatialIndex) :
      IntegrableOn (fun point => ‖gradient (partialD index function) point‖ ^ 2)
        (closedBall (0 : SpatialPoint) (3 / 2)) volume := by
    apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
    intro point hpoint
    exact ((coordinate_gradient_contDiffAt_one ((hpartialSmooth index point
      (closedBall_subset_closedBall (by norm_num) hpoint)).of_le (by simp))).continuousAt.norm.pow 2).continuousWithinAt
  have hvalueIntegrable (index : SpatialIndex) :
      IntegrableOn (fun point => partialD index function point ^ 2)
        (closedBall (0 : SpatialPoint) (7 / 4)) volume := by
    have hcontinuous : ContinuousOn (fun point => partialD index function point ^ 2)
        (closedBall (0 : SpatialPoint) (7 / 4)) :=
      fun point hpoint => ((hpartialSmooth index point hpoint).continuousAt.pow 2).continuousWithinAt
    exact hcontinuous.integrableOn_compact (isCompact_closedBall _ _)
  have hessianSum (point : SpatialPoint) :
      (∑ index : SpatialIndex, ‖gradient (partialD index function) point‖ ^ 2) = hessianSquare function point := by
    simp only [gradient_norm_sq_eq_sum, hessianSquare]
    rw [Finset.sum_comm]
  rw [← integral_finsetSum _ (fun index _ => hgradientIntegrable index)] at hsum
  simp_rw [hessianSum] at hsum
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun index _ => hvalueIntegrable index)] at hsum
  simp_rw [← gradient_norm_sq_eq_sum] at hsum
  refine ⟨hfirst, hsum.trans ?_⟩
  simpa only [hessianConstant, mul_assoc] using
    mul_le_mul_of_nonneg_left hfirst (by positivity : 0 ≤ derivativeConstant / (7 / 8 : ℝ) ^ 2)

end

end JSPPenrose.CompactFlatHessian
