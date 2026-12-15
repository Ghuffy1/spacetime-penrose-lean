module

public import JSPPenrose.UniformRegularizedFirstJet
public import JSPPenrose.UniformRegularizedSourceHolder
public import Mathlib.Analysis.Calculus.MeanValue

/-!
Uniform half-Hölder data for the principal equation obtained from the
regularized nondivergence equation by moving its drift term to the source.
All numerical constants are chosen from ellipticity and the common data bound.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem holderOnWith_of_real_distance_bound
    {Target : Type*} [PseudoMetricSpace Target]
    {region : Set SpatialPoint} {function : SpatialPoint → Target}
    (constant : ℝ) (hconstant : 0 ≤ constant) (exponent : ℝ≥0)
    (hbound : ∀ first ∈ region, ∀ last ∈ region,
      dist (function first) (function last) ≤ constant * dist first last ^ (exponent : ℝ)) :
    HolderOnWith (Real.toNNReal constant) exponent function region := by
  intro first hfirst last hlast
  have h := ENNReal.ofReal_le_ofReal (hbound first hfirst last hlast)
  rw [ENNReal.ofReal_mul hconstant,
    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg exponent.coe_nonneg,
    ← edist_dist, ← edist_dist] at h
  change _ ≤ (Real.toNNReal constant : ℝ≥0∞) * _
  simpa only [ENNReal.ofReal] using h

theorem half_holderOnWith_of_derivative_bound
    {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (function : SpatialPoint → Target) (bound : ℝ) (hbound : 0 ≤ bound)
    (hdifferentiable : ∀ point ∈ closedBall (0 : SpatialPoint) (1 / 2),
      DifferentiableAt ℝ function point)
    (hderivative : ∀ point ∈ closedBall (0 : SpatialPoint) (1 / 2),
      ‖fderiv ℝ function point‖ ≤ bound) :
    HolderOnWith (Real.toNNReal bound) (1 / 2) function (closedBall (0 : SpatialPoint) (1 / 2)) := by
  apply holderOnWith_of_real_distance_bound bound hbound
  intro first hfirst last hlast
  have hdist : dist first last ≤ 1 := by
    have hfirstNorm := mem_closedBall.mp hfirst
    have hlastNorm := mem_closedBall.mp hlast
    have htriangle := dist_triangle first (0 : SpatialPoint) last
    rw [dist_comm (0 : SpatialPoint) last] at htriangle
    linarith
  have hhalf : dist first last ≤ dist first last ^ (1 / 2 : ℝ) :=
    Real.self_le_rpow_of_le_one dist_nonneg hdist (by norm_num)
  have hlipschitz := Convex.norm_image_sub_le_of_norm_fderiv_le
    hdifferentiable hderivative (convex_closedBall (0 : SpatialPoint) (1 / 2)) hlast hfirst
  have hnorm : dist (function first) (function last) ≤ bound * dist first last := by
    simpa only [dist_eq_norm] using hlipschitz
  exact hnorm.trans (mul_le_mul_of_nonneg_left hhalf hbound)

theorem norm_gradient_sub_eq_norm_fderiv_sub
    (function : SpatialPoint → ℝ) (first last : SpatialPoint) :
    ‖gradient function first - gradient function last‖ =
      ‖fderiv ℝ function first - fderiv ℝ function last‖ := by
  change ‖(InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ function first) -
      (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ function last)‖ = _
  rw [← map_sub]
  exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.norm_map _

def regularizedPrincipalSource (coefficient : TensorField) (drift : SpatialPoint → SpatialPoint)
    (weight regularizer forcing function : SpatialPoint → ℝ) : SpatialPoint → ℝ :=
  fun point => RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function 1 point -
    fderiv ℝ function point (drift point)

theorem exists_uniform_regularized_principal_source_holder (ellipticity bound : ℝ)
    (hellipticity : 0 < ellipticity) (hbound : 0 ≤ bound) :
    ∃ gradientBound ≥ (0 : ℝ), ∃ sourceBound ≥ (0 : ℝ), ∃ sourceModulus ≥ (0 : ℝ),
    ∀ (coefficient : TensorField) (drift : SpatialPoint → SpatialPoint)
      (weight regularizer forcing function : SpatialPoint → ℝ),
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ 1 coefficient point) →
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
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        ‖Elliptic.matrixCLM (coefficient point)‖ ≤ bound) →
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
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, Elliptic.nondivOperator
        (fun other => Elliptic.matrixCLM (coefficient other)) drift (fun _ => 0) function point =
          RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function 1 point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) (1 / 2), ‖gradient function point‖ ≤ gradientBound) ∧
      HolderOnWith (Real.toNNReal bound) (1 / 2)
        (fun point => Elliptic.matrixCLM (coefficient point)) (closedBall (0 : SpatialPoint) (1 / 2)) ∧
      (∀ row column, HolderOnWith (Real.toNNReal bound) (1 / 2)
        (fun point => coefficient point row column) (closedBall (0 : SpatialPoint) (1 / 2))) ∧
      (∀ point ∈ closedBall (0 : SpatialPoint) (1 / 2),
        |regularizedPrincipalSource coefficient drift weight regularizer forcing function point| ≤ sourceBound) ∧
      HolderOnWith (Real.toNNReal sourceModulus) (1 / 2)
        (regularizedPrincipalSource coefficient drift weight regularizer forcing function)
        (closedBall (0 : SpatialPoint) (1 / 2)) ∧
      ∀ point ∈ closedBall (0 : SpatialPoint) (1 / 2),
        principalValue coefficient function point =
          regularizedPrincipalSource coefficient drift weight regularizer forcing function point := by
  obtain ⟨gradientBound, hgradientBound, hfirstJet⟩ :=
    exists_uniform_regularized_first_derivative ellipticity bound hellipticity hbound
  let metricModulus := bound * (bound / Real.sqrt ellipticity * gradientBound + bound +
      bound / (2 * Real.sqrt ellipticity) * gradientBound) +
    bound * (Real.sqrt bound * gradientBound + bound) + bound
  let sourceModulus := metricModulus + 2 * bound * gradientBound
  let sourceBound := (bound * Real.sqrt bound) * gradientBound + (bound ^ 2 + bound) + gradientBound * bound
  have hmetricModulus : 0 ≤ metricModulus := by dsimp [metricModulus]; positivity
  have hsourceModulus : 0 ≤ sourceModulus := by dsimp [sourceModulus]; positivity
  refine ⟨gradientBound, hgradientBound, sourceBound, by dsimp [sourceBound]; positivity,
    sourceModulus, hsourceModulus, ?_⟩
  intro coefficient drift weight regularizer forcing function hcoefficient hdrift hweight hregularizer
    hforcing hfunction hnonzero hcoercive hclose hoperator hoperatorDerivative hdriftBound hdriftDerivative
    hweightBound hweightDerivative hregularizerBound hregularizerDerivative hforcingBound hforcingDerivative
    hvalue hequation
  obtain ⟨hjetBound, hjetHolder⟩ := hfirstJet coefficient drift weight regularizer forcing function
    hcoefficient hdrift hweight hregularizer hforcing hfunction hnonzero hcoercive hclose hoperator
    hoperatorDerivative hdriftBound hdriftDerivative hweightBound hweightDerivative hregularizerBound
    hregularizerDerivative hforcingBound hforcingDerivative hvalue hequation
  have hsubset : closedBall (0 : SpatialPoint) (1 / 2) ⊆ closedBall (0 : SpatialPoint) 2 :=
    closedBall_subset_closedBall (by norm_num)
  have hgradient (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) (1 / 2)) :
      ‖gradient function point‖ ≤ gradientBound := by
    rw [← norm_fderiv_eq_norm_gradient]
    exact hjetBound point hpoint
  have hgradientHolder : HolderOnWith (Real.toNNReal gradientBound) (1 / 2)
      (gradient function) (closedBall (0 : SpatialPoint) (1 / 2)) := by
    apply holderOnWith_of_real_distance_bound gradientBound hgradientBound
    intro first hfirst last hlast
    simpa only [dist_eq_norm, norm_gradient_sub_eq_norm_fderiv_sub,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hjetHolder first hfirst last hlast
  have hcoefficientHolder : HolderOnWith (Real.toNNReal bound) (1 / 2)
      (fun point => Elliptic.matrixCLM (coefficient point)) (closedBall (0 : SpatialPoint) (1 / 2)) := by
    apply half_holderOnWith_of_derivative_bound _ bound hbound
    · intro point hpoint
      change DifferentiableAt ℝ (fun other => RegularizedNorm.matrixOperatorMap (coefficient other)) point
      exact (RegularizedNorm.matrixOperatorMap.contDiff.contDiffAt.comp point
        (hcoefficient point (hsubset hpoint))).differentiableAt one_ne_zero
    · exact fun point hpoint => hoperatorDerivative point (hsubset hpoint)
  have hdriftHolder : HolderOnWith (Real.toNNReal bound) (1 / 2)
      drift (closedBall (0 : SpatialPoint) (1 / 2)) :=
    half_holderOnWith_of_derivative_bound drift bound hbound
      (fun point hpoint => (hdrift point (hsubset hpoint)).differentiableAt one_ne_zero)
      (fun point hpoint => hdriftDerivative point (hsubset hpoint))
  have hweightHolder : HolderOnWith (Real.toNNReal bound) (1 / 2)
      weight (closedBall (0 : SpatialPoint) (1 / 2)) :=
    half_holderOnWith_of_derivative_bound weight bound hbound
      (fun point hpoint => (hweight point (hsubset hpoint)).differentiableAt one_ne_zero)
      (fun point hpoint => hweightDerivative point (hsubset hpoint))
  have hregularizerHolder : HolderOnWith (Real.toNNReal bound) (1 / 2)
      regularizer (closedBall (0 : SpatialPoint) (1 / 2)) :=
    half_holderOnWith_of_derivative_bound regularizer bound hbound
      (fun point hpoint => (hregularizer point (hsubset hpoint)).differentiableAt one_ne_zero)
      (fun point hpoint => hregularizerDerivative point (hsubset hpoint))
  have hforcingHolder : HolderOnWith (Real.toNNReal bound) (1 / 2)
      forcing (closedBall (0 : SpatialPoint) (1 / 2)) :=
    half_holderOnWith_of_derivative_bound forcing bound hbound
      (fun point hpoint => (hforcing point (hsubset hpoint)).differentiableAt one_ne_zero)
      (fun point hpoint => hforcingDerivative point (hsubset hpoint))
  have hweightedHolder := RegularizedNorm.weighted_metricValue_holderOnWith
    (fun point => Elliptic.matrixCLM (coefficient point)) (gradient function) regularizer weight forcing
    (1 / 2) (Real.toNNReal bound) (Real.toNNReal gradientBound) (Real.toNNReal bound)
    (Real.toNNReal bound) (Real.toNNReal bound) ellipticity bound gradientBound bound bound
    hellipticity hbound hgradientBound hbound hbound
    (fun point hpoint => hcoercive point (hsubset hpoint))
    (fun point hpoint => hoperator point (hsubset hpoint)) hgradient
    (fun point hpoint => hregularizerBound point (hsubset hpoint))
    (fun point hpoint => hweightBound point (hsubset hpoint))
    hcoefficientHolder hgradientHolder hregularizerHolder hweightHolder hforcingHolder
  have hsourceHolder : HolderOnWith (Real.toNNReal metricModulus) (1 / 2)
      (RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function 1)
      (closedBall (0 : SpatialPoint) (1 / 2)) := by
    have hsourceFunction :
        RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function 1 =
          (fun point => weight point * RegularizedNorm.metricValue
            (Elliptic.matrixCLM (coefficient point)) (gradient function point) (regularizer point) +
              forcing point) := by
      funext point
      simp only [RegularizedNorm.weightedCoordinateSource, one_mul]
    rw [hsourceFunction]
    simpa only [Real.coe_toNNReal _ hbound, Real.coe_toNNReal _ hgradientBound,
      metricModulus] using hweightedHolder
  refine ⟨hgradient, hcoefficientHolder, ?_, ?_, ?_, ?_⟩
  · intro row column
    apply holderOnWith_of_real_distance_bound bound hbound
    intro first hfirst last hlast
    have hentry : |coefficient first row column - coefficient last row column| ≤
        ‖coefficient first - coefficient last‖ := by
      simpa only [Matrix.sub_apply, Real.norm_eq_abs] using
        Matrix.norm_apply_le_norm (coefficient first - coefficient last) (i := row) (j := column)
    have hmatrix : ‖coefficient first - coefficient last‖ ≤
        ‖Elliptic.matrixCLM (coefficient first) - Elliptic.matrixCLM (coefficient last)‖ := by
      simpa only [Elliptic.matrixCLM, map_sub] using matrix_norm_le_operator_norm (coefficient first - coefficient last)
    simpa only [Real.dist_eq] using (hentry.trans hmatrix).trans (by
      simpa only [dist_eq_norm, Real.coe_toNNReal _ hbound] using hcoefficientHolder.dist_le hfirst hlast)
  · intro point hpoint
    have hsource := regularizedSource_linear_growth coefficient weight regularizer forcing function point bound hbound
      (hoperator point (hsubset hpoint))
      ((mul_nonneg hellipticity.le (sq_nonneg _)).trans (hcoercive point (hsubset hpoint) _))
      (hweightBound point (hsubset hpoint)) (hregularizerBound point (hsubset hpoint))
      (hforcingBound point (hsubset hpoint))
    have hsourceBound := hsource.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (hgradient point hpoint)
        (mul_nonneg hbound (Real.sqrt_nonneg bound))) _)
    have hdriftValue : |fderiv ℝ function point (drift point)| ≤ gradientBound * bound := by
      exact (show |fderiv ℝ function point (drift point)| ≤ ‖fderiv ℝ function point‖ * ‖drift point‖ by
        simpa only [Real.norm_eq_abs] using (fderiv ℝ function point).le_opNorm (drift point)).trans
          (mul_le_mul (hjetBound point hpoint) (hdriftBound point (hsubset hpoint)) (norm_nonneg _) hgradientBound)
    dsimp only [regularizedPrincipalSource, sourceBound]
    exact (abs_sub _ _).trans ((add_le_add hsourceBound hdriftValue).trans_eq rfl)
  · apply holderOnWith_of_real_distance_bound sourceModulus hsourceModulus
    intro first hfirst last hlast
    have hsource := hsourceHolder.dist_le hfirst hlast
    have hdrift := hdriftHolder.dist_le hfirst hlast
    have hjet := hjetHolder first hfirst last hlast
    have hpair : |fderiv ℝ function first (drift first) - fderiv ℝ function last (drift last)| ≤
        2 * bound * gradientBound * dist first last ^ (1 / 2 : ℝ) := by
      have hid : fderiv ℝ function first (drift first) - fderiv ℝ function last (drift last) =
          (fderiv ℝ function first - fderiv ℝ function last) (drift first) +
            fderiv ℝ function last (drift first - drift last) := by
        simp only [ContinuousLinearMap.sub_apply, map_sub]
        ring
      rw [hid]
      have hleft := (fderiv ℝ function first - fderiv ℝ function last).le_opNorm (drift first)
      have hright := (fderiv ℝ function last).le_opNorm (drift first - drift last)
      have hjetNorm : ‖fderiv ℝ function first - fderiv ℝ function last‖ ≤
          gradientBound * dist first last ^ (1 / 2 : ℝ) := by simpa only [dist_eq_norm] using hjet
      have hdriftNorm : ‖drift first - drift last‖ ≤ bound * dist first last ^ (1 / 2 : ℝ) := by
        simpa only [dist_eq_norm, Real.coe_toNNReal _ hbound,
          NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hdrift
      have hleftBound := mul_le_mul hjetNorm (hdriftBound first (hsubset hfirst)) (norm_nonneg _) (by positivity)
      have hrightBound := mul_le_mul (hjetBound last hlast) hdriftNorm (norm_nonneg _) hgradientBound
      have habs := abs_add_le
        ((fderiv ℝ function first - fderiv ℝ function last) (drift first))
        (fderiv ℝ function last (drift first - drift last))
      rw [Real.norm_eq_abs] at hleft hright
      nlinarith only [habs, hleft, hright, hleftBound, hrightBound]
    have hsourceNorm : |RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function 1 first -
        RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function 1 last| ≤
        metricModulus * dist first last ^ (1 / 2 : ℝ) := by
      simpa only [Real.dist_eq, Real.coe_toNNReal _ hmetricModulus,
        NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hsource
    change |regularizedPrincipalSource coefficient drift weight regularizer forcing function first -
      regularizedPrincipalSource coefficient drift weight regularizer forcing function last| ≤ _
    dsimp only [regularizedPrincipalSource]
    have habs := abs_sub
      (RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function 1 first -
        RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function 1 last)
      (fderiv ℝ function first (drift first) - fderiv ℝ function last (drift last))
    have hid : (RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function 1 first -
        fderiv ℝ function first (drift first)) -
        (RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function 1 last -
        fderiv ℝ function last (drift last)) =
        (RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function 1 first -
        RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function 1 last) -
        (fderiv ℝ function first (drift first) - fderiv ℝ function last (drift last)) := by ring
    rw [hid]
    dsimp only [sourceModulus]
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    nlinarith only [habs, hsourceNorm, hpair]
  · intro point hpoint
    exact principalValue_eq_source_sub_drift coefficient drift function _
      ((hfunction point (hsubset hpoint)).of_le (by simp)) (hequation point (hsubset hpoint))

end

end JSPPenrose.CompactFlatHessian
