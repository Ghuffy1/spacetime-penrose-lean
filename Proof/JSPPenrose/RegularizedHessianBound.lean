module

public import JSPPenrose.UniformHolderHessian
public import JSPPenrose.RegularizedHessianEnergy
public import JSPPenrose.UniformPrincipalSourceHolder

/-!
Uniform second derivative bounds at the center of a normalized smooth
regularized equation. The coefficient derivatives used quantitatively
are first derivatives. Qualitative smoothness supplies the classical
comparison representatives without entering the estimate constants.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev

theorem principalValue_contDiffAt_infty
    (coefficient : TensorField) (function : SpatialPoint → ℝ) (point : SpatialPoint)
    (hcoefficient : ContDiffAt ℝ (⊤ : ℕ∞) coefficient point)
    (hfunction : ContDiffAt ℝ (⊤ : ℕ∞) function point) :
    ContDiffAt ℝ (⊤ : ℕ∞) (principalValue coefficient function) point := by
  apply ContDiffAt.neg
  apply ContDiffAt.sum
  intro row _
  apply ContDiffAt.sum
  intro column _
  have hfirst : ContDiffAt ℝ (⊤ : ℕ∞) (partialD column function) point :=
    (hfunction.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      (contDiffAt_const (c := spatialDirection column))
  have hsecond : ContDiffAt ℝ (⊤ : ℕ∞) (partialD row (partialD column function)) point :=
    (hfirst.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      (contDiffAt_const (c := spatialDirection row))
  exact ((tensorEntryMap row column).contDiff.contDiffAt.comp point hcoefficient).mul hsecond

theorem exists_uniform_regularized_second_derivative (ellipticity bound : ℝ)
    (hellipticity : 0 < ellipticity) (hbound : 0 ≤ bound) :
    ∃ constant ≥ (0 : ℝ), ∀ (coefficient : TensorField) (drift : SpatialPoint → SpatialPoint)
      (weight regularizer forcing function : SpatialPoint → ℝ),
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ (⊤ : ℕ∞) coefficient point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ 1 drift point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ 1 weight point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ 1 regularizer point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ 1 forcing point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ (⊤ : ℕ∞) function point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, regularizer point ≠ 0) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ∀ vector : SpatialPoint,
        ellipticity * ‖vector‖ ^ 2 ≤ ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        ‖Elliptic.matrixCLM (coefficient point) - 1‖ ≤ 1 / 6) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ‖Elliptic.matrixCLM (coefficient point)‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        ‖fderiv ℝ (fun other => Elliptic.matrixCLM (coefficient other)) point‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ‖drift point‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ‖fderiv ℝ drift point‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, |weight point| ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ‖fderiv ℝ weight point‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, |regularizer point| ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ‖fderiv ℝ regularizer point‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, |forcing point| ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ‖fderiv ℝ forcing point‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, |function point| ≤ bound) →
      (Elliptic.matrixCLM (coefficient 0) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, Elliptic.nondivOperator
        (fun other => Elliptic.matrixCLM (coefficient other)) drift (fun _ => 0) function point =
          RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function 1 point) →
      ‖iteratedFDeriv ℝ 2 function (0 : SpatialPoint)‖ ≤ constant := by
  obtain ⟨gradientBound, _hgradientBound, sourceBound, _hsourceBound, sourceModulus, hsourceModulus, hholder⟩ :=
    exists_uniform_regularized_principal_source_holder ellipticity bound hellipticity hbound
  obtain ⟨energy, henergy, henergyEstimate⟩ :=
    exists_uniform_regularized_hessian_energy ellipticity bound hellipticity hbound
  let energyBound := energy / volume.real (closedBall (0 : SpatialPoint) (1 / 4))
  have hvolume : 0 < volume.real (closedBall (0 : SpatialPoint) (1 / 4)) :=
    closedBall_real_volume_positive 0 (by norm_num)
  have henergyBound : 0 ≤ energyBound := div_nonneg henergy hvolume.le
  obtain ⟨hessianConstant, hhessianConstant, hhessianEstimate⟩ :=
    exists_uniform_holder_hessian_bound ellipticity bound (1 / 4) energyBound
      (Real.toNNReal bound) (Real.toNNReal sourceModulus) (1 / 2)
      hellipticity hbound (by norm_num) henergyBound (by norm_num)
  obtain ⟨derivativeConstant, hderivativeConstant, hderivativeEstimate⟩ :=
    exists_frobeniusHessian_derivative_bound
  refine ⟨(derivativeConstant : ℝ) * hessianConstant, by positivity, ?_⟩
  intro coefficient drift weight regularizer forcing function hcoefficient hdrift hweight hregularizer
    hforcing hfunction hnonzero hcoercive hclose hoperator hoperatorDerivative hdriftBound hdriftDerivative
    hweightBound hweightDerivative hregularizerBound hregularizerDerivative hforcingBound hforcingDerivative
    hvalue hsymmetric hequation
  have hcoefficientOne (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      ContDiffAt ℝ 1 coefficient point := (hcoefficient point hpoint).of_le (by simp)
  obtain ⟨_hgradient, _hoperatorHolder, hentryHolder, _hsource, hsourceHolder, hprincipal⟩ :=
    hholder coefficient drift weight regularizer forcing function hcoefficientOne hdrift hweight hregularizer
      hforcing hfunction hnonzero hcoercive hclose hoperator hoperatorDerivative hdriftBound hdriftDerivative
      hweightBound hweightDerivative hregularizerBound hregularizerDerivative hforcingBound hforcingDerivative
      hvalue hequation
  have henergyLocal := henergyEstimate coefficient drift weight regularizer forcing function
    hcoefficientOne hdrift hweight hregularizer hforcing hfunction hnonzero hcoercive hclose hoperator
    hoperatorDerivative hdriftBound hweightBound hregularizerBound hforcingBound hvalue hequation
  have hsmall : closedBall (0 : SpatialPoint) (1 / 4) ⊆ closedBall (0 : SpatialPoint) (1 / 2) :=
    closedBall_subset_closedBall (by norm_num)
  have hsmallOuter : closedBall (0 : SpatialPoint) (1 / 4) ⊆ closedBall (0 : SpatialPoint) 2 :=
    closedBall_subset_closedBall (by norm_num)
  have hzero : (0 : SpatialPoint) ∈ closedBall (0 : SpatialPoint) 2 := mem_closedBall_self (by norm_num)
  have hentries (row column : SpatialIndex) : |coefficient 0 row column| ≤ bound := by
    have hentry : |coefficient 0 row column| ≤ ‖coefficient 0‖ := by
      calc
        |coefficient 0 row column| = ‖coefficient 0 row column‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖coefficient 0‖ := Matrix.norm_apply_le_norm (coefficient 0) (i := row) (j := column)
    exact hentry.trans ((matrix_norm_le_operator_norm _).trans (hoperator 0 hzero))
  have hentryClose (row column : SpatialIndex) :
      |coefficient 0 row column - (1 : CovariantTensor) row column| ≤ 1 / 6 := by
    have hentry : |(coefficient 0 - 1) row column| ≤ ‖coefficient 0 - 1‖ := by
      calc
        |(coefficient 0 - 1) row column| = ‖(coefficient 0 - 1) row column‖ :=
          (Real.norm_eq_abs _).symm
        _ ≤ ‖coefficient 0 - 1‖ :=
          Matrix.norm_apply_le_norm (coefficient 0 - 1) (i := row) (j := column)
    have hnorm : ‖coefficient 0 - 1‖ ≤ ‖Elliptic.matrixCLM (coefficient 0) - 1‖ := by
      simpa only [Elliptic.matrixCLM, map_sub, map_one] using matrix_norm_le_operator_norm (coefficient 0 - 1)
    exact hentry.trans (hnorm.trans (hclose 0 hzero))
  have hprincipalHolder : HolderOnWith (Real.toNNReal sourceModulus) (1 / 2)
      (principalValue coefficient function) (closedBall (0 : SpatialPoint) (1 / 4)) := by
    intro first hfirst last hlast
    rw [hprincipal first (hsmall hfirst), hprincipal last (hsmall hlast)]
    exact hsourceHolder first (hsmall hfirst) last (hsmall hlast)
  have hhessianContinuous : ContinuousOn (hessianSquare function) (closedBall (0 : SpatialPoint) (3 / 2)) :=
    hessianSquare_continuousOn_of_smooth function _
      (fun point hpoint => hfunction point (closedBall_subset_closedBall (by norm_num) hpoint))
  have hsmallEnergy : closedBall (0 : SpatialPoint) (1 / 4) ⊆ closedBall (0 : SpatialPoint) (3 / 2) :=
    closedBall_subset_closedBall (by norm_num)
  have hrestrictedEnergy : (∫ point in closedBall (0 : SpatialPoint) (1 / 4), hessianSquare function point) ≤ energy :=
    (setIntegral_mono_set (hhessianContinuous.integrableOn_compact (μ := volume) (isCompact_closedBall _ _))
      (Eventually.of_forall fun point => hessianSquare_nonnegative function point)
      (Eventually.of_forall fun point hpoint => hsmallEnergy hpoint)).trans henergyLocal
  have hnormalizedEnergy : (∫ point in closedBall (0 : SpatialPoint) (1 / 4), hessianSquare function point) ≤
      energyBound * volume.real (closedBall (0 : SpatialPoint) (1 / 4)) := by
    rwa [show energyBound * volume.real (closedBall (0 : SpatialPoint) (1 / 4)) = energy from
      div_mul_cancel₀ _ hvolume.ne']
  have hhessian := hhessianEstimate coefficient function (principalValue coefficient function) 0
    hentries hentryClose (hcoercive 0 hzero) (hoperator 0 hzero) hsymmetric
    (fun point hpoint => hcoefficient point (hsmallOuter hpoint))
    (fun point hpoint => hfunction point (hsmallOuter hpoint))
    (fun point hpoint => principalValue_contDiffAt_infty coefficient function point
      (hcoefficient point (hsmallOuter hpoint)) (hfunction point (hsmallOuter hpoint)))
    (fun _ _ => rfl) (fun row column => (hentryHolder row column).mono hsmall)
    hprincipalHolder hnormalizedEnergy
  exact (hderivativeEstimate function 0 ((hfunction 0 hzero).of_le (by simp))).trans
    (mul_le_mul_of_nonneg_left hhessian derivativeConstant.coe_nonneg)

end

end JSPPenrose.CompactFlatHessian
