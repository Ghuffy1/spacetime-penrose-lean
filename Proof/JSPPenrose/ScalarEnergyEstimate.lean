module

public import JSPPenrose.ScalarWeakForm
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
Testing a divergence-form equation with a cutoff squared times its
solution controls the local gradient energy. The source may grow
linearly in the gradient. Young's inequality absorbs that contribution
without a smallness hypothesis on its coefficient.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

theorem young_product_energy_bound {ellipticity : ℝ} (hpositive : 0 < ellipticity)
    (first second : ℝ) :
    first * second ≤ ellipticity / 4 * first ^ 2 + second ^ 2 / ellipticity := by
  have h := two_mul_le_add_mul_sq (a := first) (b := second)
    (show 0 < ellipticity / 2 by positivity)
  calc
    first * second = (2 * first * second) / 2 := by ring
    _ ≤ ((ellipticity / 2) * first ^ 2 + (ellipticity / 2)⁻¹ * second ^ 2) / 2 :=
      (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr h
    _ = ellipticity / 4 * first ^ 2 + second ^ 2 / ellipticity := by
      field_simp [hpositive.ne']
      ring

theorem source_cutoff_young_bound
    {ellipticity : ℝ} (hpositive : 0 < ellipticity)
    (cutoff value gradientSize cutoffGradientSize source driftBound fluxBound forcingBound : ℝ)
    (_hgradient : 0 ≤ gradientSize) (_hforcing : 0 ≤ forcingBound)
    (hsource : |source| ≤ driftBound * gradientSize + forcingBound) :
    cutoff ^ 2 * value * source +
        2 * |cutoff| * |value| * fluxBound * gradientSize * cutoffGradientSize ≤
      ellipticity / 2 * cutoff ^ 2 * gradientSize ^ 2 +
        (driftBound ^ 2 / ellipticity + 1 / 2) * cutoff ^ 2 * value ^ 2 +
        (4 * fluxBound ^ 2 / ellipticity) * value ^ 2 * cutoffGradientSize ^ 2 +
        (1 / 2) * cutoff ^ 2 * forcingBound ^ 2 := by
  have hvalue : value * source ≤ |value| * |source| := by
    simpa only [abs_mul] using le_abs_self (value * source)
  have hsourceTerm : cutoff ^ 2 * value * source ≤
      cutoff ^ 2 * |value| * (driftBound * gradientSize + forcingBound) := by
    calc
      cutoff ^ 2 * value * source = cutoff ^ 2 * (value * source) := by ring
      _ ≤ cutoff ^ 2 * (|value| * |source|) :=
        mul_le_mul_of_nonneg_left hvalue (sq_nonneg _)
      _ ≤ cutoff ^ 2 * (|value| * (driftBound * gradientSize + forcingBound)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsource (abs_nonneg _)) (sq_nonneg _)
      _ = _ := by ring
  have hdrift := young_product_energy_bound hpositive
    (|cutoff| * gradientSize) (driftBound * |cutoff| * |value|)
  have hcross := young_product_energy_bound hpositive
    (|cutoff| * gradientSize) (2 * fluxBound * |value| * cutoffGradientSize)
  have hforce : (|cutoff| * |value|) * (|cutoff| * forcingBound) ≤
      ((|cutoff| * |value|) ^ 2 + (|cutoff| * forcingBound) ^ 2) / 2 := by
    nlinarith only [two_mul_le_add_sq (|cutoff| * |value|) (|cutoff| * forcingBound)]
  have hsum := add_le_add (add_le_add hdrift hcross) hforce
  have habsCutoff := sq_abs cutoff
  have habsValue := sq_abs value
  calc
    cutoff ^ 2 * value * source +
        2 * |cutoff| * |value| * fluxBound * gradientSize * cutoffGradientSize ≤
      cutoff ^ 2 * |value| * (driftBound * gradientSize + forcingBound) +
        2 * |cutoff| * |value| * fluxBound * gradientSize * cutoffGradientSize :=
      add_le_add_left hsourceTerm _
    _ = (|cutoff| * gradientSize) * (driftBound * |cutoff| * |value|) +
        (|cutoff| * gradientSize) * (2 * fluxBound * |value| * cutoffGradientSize) +
        (|cutoff| * |value|) * (|cutoff| * forcingBound) := by
      rw [← habsCutoff]
      ring
    _ ≤ _ := by
      convert hsum using 1
      simp only [mul_pow, sq_abs]
      ring

theorem semilinear_energy_pointwise
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ellipticity : ℝ} (hpositive : 0 < ellipticity)
    (gradient cutoffGradient flux : E) (cutoff value source driftBound fluxBound forcingBound : ℝ)
    (hforcing : 0 ≤ forcingBound)
    (hcoercive : ellipticity * ‖gradient‖ ^ 2 ≤ ⟪flux, gradient⟫)
    (hflux : ‖flux‖ ≤ fluxBound * ‖gradient‖)
    (hsource : |source| ≤ driftBound * ‖gradient‖ + forcingBound) :
    ellipticity / 2 * (cutoff ^ 2 * ‖gradient‖ ^ 2) ≤
      (cutoff ^ 2 * ⟪flux, gradient⟫ +
        2 * cutoff * value * ⟪flux, cutoffGradient⟫ - cutoff ^ 2 * value * source) +
      ((driftBound ^ 2 / ellipticity + 1 / 2) * (cutoff ^ 2 * value ^ 2) +
        (4 * fluxBound ^ 2 / ellipticity) * (value ^ 2 * ‖cutoffGradient‖ ^ 2) +
        (forcingBound ^ 2 / 2) * cutoff ^ 2) := by
  have hinner : |⟪flux, cutoffGradient⟫| ≤ fluxBound * ‖gradient‖ * ‖cutoffGradient‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hflux (norm_nonneg _))
  have hcross : -(2 * cutoff * value * ⟪flux, cutoffGradient⟫) ≤
      2 * |cutoff| * |value| * fluxBound * ‖gradient‖ * ‖cutoffGradient‖ := by
    calc
      -(2 * cutoff * value * ⟪flux, cutoffGradient⟫) ≤
          |2 * cutoff * value * ⟪flux, cutoffGradient⟫| := neg_le_abs _
      _ = 2 * |cutoff| * |value| * |⟪flux, cutoffGradient⟫| := by
        simp only [abs_mul, show |(2 : ℝ)| = 2 from by norm_num]
      _ ≤ 2 * |cutoff| * |value| * (fluxBound * ‖gradient‖ * ‖cutoffGradient‖) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = _ := by ring
  have hquadratic := mul_le_mul_of_nonneg_left hcoercive (sq_nonneg cutoff)
  have hyoung := source_cutoff_young_bound hpositive cutoff value ‖gradient‖ ‖cutoffGradient‖
    source driftBound fluxBound forcingBound (norm_nonneg _) hforcing hsource
  nlinarith only [hcross, hquadratic, hyoung]

theorem semilinear_energy_of_tested_identity
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (measure : Measure X) (gradient cutoffGradient flux : X → E)
    (cutoff value source : X → ℝ) {ellipticity : ℝ} (hpositive : 0 < ellipticity)
    (driftBound fluxBound forcingBound : ℝ) (hforcing : 0 ≤ forcingBound)
    (hgradient : Integrable (fun point => cutoff point ^ 2 * ‖gradient point‖ ^ 2) measure)
    (hvalue : Integrable (fun point => cutoff point ^ 2 * value point ^ 2) measure)
    (hcutoff : Integrable (fun point => value point ^ 2 * ‖cutoffGradient point‖ ^ 2) measure)
    (hcutoffSquare : Integrable (fun point => cutoff point ^ 2) measure)
    (hdefect : Integrable (fun point => cutoff point ^ 2 * ⟪flux point, gradient point⟫ +
      2 * cutoff point * value point * ⟪flux point, cutoffGradient point⟫ -
      cutoff point ^ 2 * value point * source point) measure)
    (htested : (∫ point, cutoff point ^ 2 * ⟪flux point, gradient point⟫ +
      2 * cutoff point * value point * ⟪flux point, cutoffGradient point⟫ -
      cutoff point ^ 2 * value point * source point ∂measure) = 0)
    (hcoefficients : ∀ᵐ point ∂measure, cutoff point ≠ 0 →
      ellipticity * ‖gradient point‖ ^ 2 ≤ ⟪flux point, gradient point⟫ ∧
      ‖flux point‖ ≤ fluxBound * ‖gradient point‖ ∧
      |source point| ≤ driftBound * ‖gradient point‖ + forcingBound) :
    ellipticity / 2 * (∫ point, cutoff point ^ 2 * ‖gradient point‖ ^ 2 ∂measure) ≤
      (driftBound ^ 2 / ellipticity + 1 / 2) *
        (∫ point, cutoff point ^ 2 * value point ^ 2 ∂measure) +
      (4 * fluxBound ^ 2 / ellipticity) *
        (∫ point, value point ^ 2 * ‖cutoffGradient point‖ ^ 2 ∂measure) +
      (forcingBound ^ 2 / 2) * (∫ point, cutoff point ^ 2 ∂measure) := by
  have hright := ((hvalue.const_mul (driftBound ^ 2 / ellipticity + 1 / 2)).add
    (hcutoff.const_mul (4 * fluxBound ^ 2 / ellipticity))).add
    (hcutoffSquare.const_mul (forcingBound ^ 2 / 2))
  have hbound := integral_mono_ae (hgradient.const_mul (ellipticity / 2))
    (hdefect.add hright) (by
      filter_upwards [hcoefficients] with point hpoint
      by_cases hnonzero : cutoff point ≠ 0
      · obtain ⟨hcoercive, hflux, hsource⟩ := hpoint hnonzero
        exact semilinear_energy_pointwise hpositive (gradient point) (cutoffGradient point)
          (flux point) (cutoff point) (value point) (source point) driftBound fluxBound forcingBound
          hforcing hcoercive hflux hsource
      · have hzero : cutoff point = 0 := not_ne_iff.mp hnonzero
        dsimp only [Pi.add_apply]
        simp only [hzero, zero_pow two_ne_zero,
          zero_mul, mul_zero, zero_add, sub_zero]
        have hcoefficient : 0 ≤ 4 * fluxBound ^ 2 / ellipticity :=
          div_nonneg (by positivity) hpositive.le
        simpa only [add_zero] using mul_nonneg hcoefficient
          (mul_nonneg (sq_nonneg (value point)) (sq_nonneg ‖cutoffGradient point‖)))
  rw [integral_add' hdefect hright, htested, zero_add,
    integral_add' ((hvalue.const_mul _).add (hcutoff.const_mul _)) (hcutoffSquare.const_mul _),
    integral_add' (hvalue.const_mul _) (hcutoff.const_mul _)] at hbound
  simpa only [integral_const_mul] using hbound

theorem cutoff_test_fderiv (cutoff function : SpatialPoint → ℝ) (point vector : SpatialPoint)
    (hcutoff : DifferentiableAt ℝ cutoff point) (hfunction : DifferentiableAt ℝ function point) :
    fderiv ℝ (fun other => cutoff other ^ 2 * function other) point vector =
      cutoff point ^ 2 * ⟪vector, gradient function point⟫ +
        2 * cutoff point * function point * ⟪vector, gradient cutoff point⟫ := by
  have hproduct := (hcutoff.hasFDerivAt.pow 2).mul hfunction.hasFDerivAt
  change fderiv ℝ ((fun other => cutoff other ^ 2) * function) point vector = _
  rw [hproduct.fderiv]
  simp only [Nat.cast_ofNat, nsmul_eq_mul]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [← inner_gradient_left, ← inner_gradient_left]
  rw [real_inner_comm (gradient function point), real_inner_comm (gradient cutoff point)]
  ring

theorem integrable_of_tsupport_subset_compact
    (function : SpatialPoint → ℝ) (compact : Set SpatialPoint)
    (hcompact : IsCompact compact) (hcontinuous : ContinuousOn function compact)
    (hsupport : Function.support function ⊆ compact) : Integrable function := by
  exact (integrableOn_iff_integrable_of_support_subset hsupport).mp
    (hcontinuous.integrableOn_compact hcompact)

theorem smooth_cutoff_energy_of_divergence_identity
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (function source cutoff : SpatialPoint → ℝ)
    (hfunction : ∀ point ∈ tsupport cutoff, ContDiffAt ℝ 2 function point)
    (hcutoff : ContDiff ℝ 2 cutoff)
    (hsupport : HasCompactSupport cutoff)
    (hcoefficient : ContinuousOn coefficient (tsupport cutoff))
    (hsource : ContinuousOn source (tsupport cutoff))
    {ellipticity : ℝ} (hpositive : 0 < ellipticity)
    (driftBound fluxBound forcingBound : ℝ) (hforcing : 0 ≤ forcingBound)
    (helliptic : ∀ point ∈ tsupport cutoff, ∀ vector,
      ellipticity * ‖vector‖ ^ 2 ≤ ⟪coefficient point vector, vector⟫)
    (hflux : ∀ point ∈ tsupport cutoff, ‖coefficient point‖ ≤ fluxBound)
    (hgrowth : ∀ point ∈ tsupport cutoff,
      |source point| ≤ driftBound * ‖gradient function point‖ + forcingBound)
    (htested : (∫ point,
      fderiv ℝ (fun other => cutoff other ^ 2 * function other) point
        (coefficient point (gradient function point)) -
      cutoff point ^ 2 * function point * source point) = 0) :
    ellipticity / 2 * (∫ point, cutoff point ^ 2 * ‖gradient function point‖ ^ 2) ≤
      (driftBound ^ 2 / ellipticity + 1 / 2) *
        (∫ point, cutoff point ^ 2 * function point ^ 2) +
      (4 * fluxBound ^ 2 / ellipticity) *
        (∫ point, function point ^ 2 * ‖gradient cutoff point‖ ^ 2) +
      (forcingBound ^ 2 / 2) * (∫ point, cutoff point ^ 2) := by
  have hgradient : ContinuousOn (gradient function) (tsupport cutoff) := by
    intro point hpoint
    change ContinuousWithinAt
      (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ function other))
      (tsupport cutoff) point
    exact ((InnerProductSpace.toDual ℝ SpatialPoint).symm.continuousAt.comp
      ((hfunction point hpoint).continuousAt_fderiv (by norm_num))).continuousWithinAt
  have hcutoffGradient : Continuous (gradient cutoff) := by
    change Continuous (fun point =>
      (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ cutoff point))
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp
      (hcutoff.continuous_fderiv (by norm_num))
  have hfunctionContinuous : ContinuousOn function (tsupport cutoff) :=
    fun point hpoint => (hfunction point hpoint).continuousAt.continuousWithinAt
  have hcutoffDiff := hcutoff.differentiable (by norm_num)
  have hfluxContinuous : ContinuousOn
      (fun point => coefficient point (gradient function point)) (tsupport cutoff) :=
    hcoefficient.clm_apply hgradient
  have henergyContinuous := (hcutoff.continuous.continuousOn.pow 2).mul (hgradient.norm.pow 2)
  have hvalueContinuous := (hcutoff.continuous.continuousOn.pow 2).mul (hfunctionContinuous.pow 2)
  have hcutoffContinuous := (hfunctionContinuous.pow 2).mul (hcutoffGradient.continuousOn.norm.pow 2)
  have henergy : Integrable (fun point => cutoff point ^ 2 * ‖gradient function point‖ ^ 2) :=
    integrable_of_tsupport_subset_compact _ _ hsupport henergyContinuous (by
      intro point hpoint
      by_contra houtside
      exact hpoint (by simp only [image_eq_zero_of_notMem_tsupport houtside, zero_pow two_ne_zero, zero_mul]))
  have hvalue : Integrable (fun point => cutoff point ^ 2 * function point ^ 2) :=
    integrable_of_tsupport_subset_compact _ _ hsupport hvalueContinuous (by
      intro point hpoint
      by_contra houtside
      exact hpoint (by simp only [image_eq_zero_of_notMem_tsupport houtside, zero_pow two_ne_zero, zero_mul]))
  have hcutoffEnergy : Integrable (fun point => function point ^ 2 * ‖gradient cutoff point‖ ^ 2) :=
    integrable_of_tsupport_subset_compact _ _ hsupport hcutoffContinuous (by
      intro point hpoint
      by_contra houtside
      have hzero : gradient cutoff point = 0 := by
        rw [gradient, fderiv_of_notMem_tsupport ℝ houtside, map_zero]
      exact hpoint (by simp only [hzero, norm_zero, zero_pow two_ne_zero, mul_zero]))
  have hcutoffSquare : Integrable (fun point => cutoff point ^ 2) :=
    integrable_of_tsupport_subset_compact _ _ hsupport (hcutoff.continuous.pow 2).continuousOn (by
      intro point hpoint
      by_contra houtside
      exact hpoint (by simp only [image_eq_zero_of_notMem_tsupport houtside, zero_pow two_ne_zero]))
  have hdefect : Integrable (fun point =>
      cutoff point ^ 2 * ⟪coefficient point (gradient function point), gradient function point⟫ +
      2 * cutoff point * function point * ⟪coefficient point (gradient function point), gradient cutoff point⟫ -
      cutoff point ^ 2 * function point * source point) := by
    apply integrable_of_tsupport_subset_compact _ _ hsupport
    · exact (((hcutoff.continuous.continuousOn.pow 2).mul (hfluxContinuous.inner hgradient)).add
        (((continuousOn_const.mul hcutoff.continuous.continuousOn).mul hfunctionContinuous).mul
          (hfluxContinuous.inner hcutoffGradient.continuousOn))).sub
        (((hcutoff.continuous.continuousOn.pow 2).mul hfunctionContinuous).mul hsource)
    · intro point hpoint
      by_contra houtside
      exact hpoint (by simp only [image_eq_zero_of_notMem_tsupport houtside,
        zero_pow two_ne_zero, zero_mul, mul_zero, zero_add, sub_zero])
  apply semilinear_energy_of_tested_identity volume (gradient function) (gradient cutoff)
    (fun point => coefficient point (gradient function point)) cutoff function source hpositive
    driftBound fluxBound forcingBound hforcing henergy hvalue hcutoffEnergy hcutoffSquare hdefect
  · convert htested using 1
    apply integral_congr_ae
    apply Eventually.of_forall
    intro point
    dsimp only
    by_cases hpoint : point ∈ tsupport cutoff
    · rw [cutoff_test_fderiv cutoff function point _ (hcutoffDiff point)
        ((hfunction point hpoint).differentiableAt (by norm_num))]
    · have hzero : cutoff =ᶠ[𝓝 point] 0 := notMem_tsupport_iff_eventuallyEq.mp hpoint
      have htestZero : (fun other => cutoff other ^ 2 * function other) =ᶠ[𝓝 point] 0 := by
        filter_upwards [hzero] with other hother
        simp only [hother, Pi.zero_apply, zero_pow two_ne_zero, zero_mul]
      rw [htestZero.fderiv_eq, fderiv_zero]
      simp only [image_eq_zero_of_notMem_tsupport hpoint, zero_pow two_ne_zero, zero_mul, mul_zero,
        zero_add, sub_zero, Pi.zero_apply, zero_apply]
  · apply Eventually.of_forall
    intro point hnonzero
    have hpoint : point ∈ tsupport cutoff := subset_tsupport cutoff hnonzero
    exact ⟨helliptic point hpoint _,
      ((coefficient point).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hflux point hpoint) (norm_nonneg _)), hgrowth point hpoint⟩

theorem gradient_coordinate_apply (function : SpatialPoint → ℝ) (point : SpatialPoint)
    (index : SpatialIndex) : gradient function point index = partialDerivative index function point := by
  rw [partialDerivative, ← inner_gradient_left]
  simpa only [EuclideanSpace.basisFun_apply, spatialDirection] using
    (EuclideanSpace.inner_basisFun_real SpatialIndex (gradient function point) index).symm

theorem laplacianFluxVector_eq_weightedPrincipal
    (metric : TensorField) (function : SpatialPoint → ℝ) (point : SpatialPoint)
    (index : SpatialIndex) :
    laplacianFluxVector metric function point index =
      (Real.sqrt (metric point).det • coordinatePrincipal metric point (gradient function point)) index := by
  simp only [laplacianFluxVector, weightedInverseMetric, Matrix.smul_apply,
    coordinatePrincipal, Elliptic.matrixCLM_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum, gradient_coordinate_apply]
  apply Finset.sum_congr rfl
  intro other _
  ring

theorem fderiv_weightedPrincipal_eq_flux_sum
    (metric : TensorField) (function test : SpatialPoint → ℝ) (point : SpatialPoint) :
    fderiv ℝ test point
        ((Real.sqrt (metric point).det • coordinatePrincipal metric point) (gradient function point)) =
      ∑ index, partialDerivative index test point * laplacianFluxVector metric function point index := by
  rw [Elliptic.fderiv_eq_sum_partial]
  apply Finset.sum_congr rfl
  intro index _
  rw [laplacianFluxVector_eq_weightedPrincipal]
  simp only [smul_apply]
  ring

theorem coordinate_equation_cutoff_energy
    (metric : TensorField) (function source cutoff : SpatialPoint → ℝ)
    (hfunction : ∀ point ∈ tsupport cutoff, ContDiffAt ℝ 2 function point)
    (hcutoff : ContDiff ℝ 2 cutoff)
    (hsupport : HasCompactSupport cutoff)
    (hmetric : ∀ point ∈ tsupport cutoff, ContDiffAt ℝ ∞ metric point)
    (hdet : ∀ point ∈ tsupport cutoff, 0 < (metric point).det)
    (hsymmetric : ∀ point i j, metric point i j = metric point j i)
    (hsource : ContinuousOn source (tsupport cutoff))
    (hequation : ∀ point ∈ tsupport cutoff, -coordinateLaplacian metric function point = source point)
    {ellipticity : ℝ} (hpositive : 0 < ellipticity)
    (driftBound fluxBound forcingBound : ℝ) (hforcing : 0 ≤ forcingBound)
    (helliptic : ∀ point ∈ tsupport cutoff, ∀ vector,
      ellipticity * ‖vector‖ ^ 2 ≤
        ⟪(Real.sqrt (metric point).det • coordinatePrincipal metric point) vector, vector⟫)
    (hflux : ∀ point ∈ tsupport cutoff,
      ‖Real.sqrt (metric point).det • coordinatePrincipal metric point‖ ≤ fluxBound)
    (hgrowth : ∀ point ∈ tsupport cutoff,
      |Real.sqrt (metric point).det * source point| ≤
        driftBound * ‖gradient function point‖ + forcingBound) :
    ellipticity / 2 * (∫ point, cutoff point ^ 2 * ‖gradient function point‖ ^ 2) ≤
      (driftBound ^ 2 / ellipticity + 1 / 2) *
        (∫ point, cutoff point ^ 2 * function point ^ 2) +
      (4 * fluxBound ^ 2 / ellipticity) *
        (∫ point, function point ^ 2 * ‖gradient cutoff point‖ ^ 2) +
      (forcingBound ^ 2 / 2) * (∫ point, cutoff point ^ 2) := by
  have hdensity : ContinuousOn (fun point => Real.sqrt (metric point).det) (tsupport cutoff) := by
    intro point hpoint
    exact ((contDiffAt_tensor_det (fun i j =>
      (tensorEntryMap i j).contDiff.contDiffAt.comp point (hmetric point hpoint))).sqrt
        (hdet point hpoint).ne').continuousAt.continuousWithinAt
  have hinverse : ContinuousOn (fun point => (metric point)⁻¹) (tsupport cutoff) := by
    intro point hpoint
    exact (contDiffAt_tensor_inverse (hmetric point hpoint)
      (hdet point hpoint).ne').continuousAt.continuousWithinAt
  have hmatrix : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hcoefficient : ContinuousOn
      (fun point => Real.sqrt (metric point).det • coordinatePrincipal metric point) (tsupport cutoff) :=
    hdensity.smul (hmatrix.comp_continuousOn hinverse)
  apply smooth_cutoff_energy_of_divergence_identity
    (fun point => Real.sqrt (metric point).det • coordinatePrincipal metric point)
    function (fun point => Real.sqrt (metric point).det * source point) cutoff
    hfunction hcutoff hsupport hcoefficient (hdensity.mul hsource)
    hpositive driftBound fluxBound forcingBound hforcing helliptic hflux hgrowth
  let test := fun point => cutoff point ^ 2 * function point
  have htest : ContDiff ℝ 1 test := by
    apply contDiff_iff_contDiffAt.mpr
    intro point
    by_cases hpoint : point ∈ tsupport cutoff
    · exact (((hcutoff.contDiffAt (x := point)).pow 2).mul
        (hfunction point hpoint)).of_le (by norm_num)
    · have hzero : cutoff =ᶠ[𝓝 point] 0 := notMem_tsupport_iff_eventuallyEq.mp hpoint
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hzero] with other hother
      simp only [test, hother, Pi.zero_apply, zero_pow two_ne_zero, zero_mul]
  have htestSupport : tsupport test ⊆ tsupport cutoff := by
    apply closure_mono
    intro point hpoint
    by_contra hzero
    have hzero' : cutoff point = 0 := not_ne_iff.mp hzero
    exact hpoint (by simp only [test, hzero', zero_pow two_ne_zero, zero_mul])
  have htestCompact : HasCompactSupport test :=
    hsupport.of_isClosed_subset (isClosed_tsupport test) htestSupport
  have hidentity := integral_coordinate_equation_test metric function source test htest htestCompact
    (fun point hpoint => hmetric point (htestSupport hpoint))
    (fun point hpoint => hfunction point (htestSupport hpoint))
    (fun point hpoint => hdet point (htestSupport hpoint)) hsymmetric
    (fun point hpoint => hequation point (htestSupport hpoint))
  convert hidentity using 1
  apply integral_congr_ae
  exact Eventually.of_forall fun point => by
    dsimp only
    rw [fderiv_weightedPrincipal_eq_flux_sum]
    dsimp only [test]
    ring

theorem exists_weighted_principal_bounds_on_compact
    (metric : TensorField) (compact : Set SpatialPoint) (hcompact : IsCompact compact)
    (hnonempty : compact.Nonempty)
    (hmetric : ∀ point ∈ compact, ContDiffAt ℝ ∞ metric point)
    (hpositive : ∀ point ∈ compact, (metric point).PosDef) :
    ∃ ellipticity > (0 : ℝ), ∃ fluxBound ≥ (0 : ℝ),
      (∀ point ∈ compact, ∀ vector,
        ellipticity * ‖vector‖ ^ 2 ≤
          ⟪(Real.sqrt (metric point).det • coordinatePrincipal metric point) vector, vector⟫) ∧
      (∀ point ∈ compact,
        ‖Real.sqrt (metric point).det • coordinatePrincipal metric point‖ ≤ fluxBound) := by
  have hdensity : ContinuousOn (fun point => Real.sqrt (metric point).det) compact := by
    intro point hpoint
    exact ((contDiffAt_tensor_det (fun i j =>
      (tensorEntryMap i j).contDiff.contDiffAt.comp point (hmetric point hpoint))).sqrt
        (hpositive point hpoint).det_pos.ne').continuousAt.continuousWithinAt
  have hinverse : ContinuousOn (fun point => (metric point)⁻¹) compact := by
    intro point hpoint
    exact (contDiffAt_tensor_inverse (hmetric point hpoint)
      (hpositive point hpoint).det_pos.ne').continuousAt.continuousWithinAt
  have hmatrix : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hcontinuous : ContinuousOn
      (fun point => Real.sqrt (metric point).det • coordinatePrincipal metric point) compact :=
    hdensity.smul (hmatrix.comp_continuousOn hinverse)
  obtain ⟨ellipticity, hellipticity, helliptic⟩ :=
    Elliptic.exists_uniformlyElliptic_on_compact
      (fun point => Real.sqrt (metric point).det • coordinatePrincipal metric point)
      compact hcompact hnonempty hcontinuous
      (by
        intro point hpoint first second
        change inner ℝ ((Real.sqrt (metric point).det • coordinatePrincipal metric point) first) second =
          inner ℝ first ((Real.sqrt (metric point).det • coordinatePrincipal metric point) second)
        rw [smul_apply, real_inner_smul_left, smul_apply, real_inner_smul_right]
        exact congrArg (fun value => Real.sqrt (metric point).det * value)
          (coordinatePrincipal_symmetric (hpositive point hpoint) first second))
      (by
        intro point hpoint vector hvector
        rw [smul_apply, real_inner_smul_left]
        exact mul_pos (Real.sqrt_pos.mpr (hpositive point hpoint).det_pos)
          (coordinatePrincipal_positive (hpositive point hpoint) vector hvector))
  obtain ⟨fluxBound, hfluxBound⟩ := hcompact.exists_bound_of_continuousOn hcontinuous
  exact ⟨ellipticity, hellipticity, max 0 fluxBound, le_max_left _ _, helliptic.coercive,
    fun point hpoint => (hfluxBound point hpoint).trans (le_max_right _ _)⟩

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem gradient_eq_coordinates_at
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : M → ℝ) {point : SpatialPoint} (hpoint : point ∈ coordinateChart.chart.target)
    (hdifferentiable : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (coordinateChart.chart.symm point)) :
    data.gradient function (coordinateChart.chart.symm point) =
      ∑ index, coordinateGradient (coordinateChart.metricInCoordinates data)
        (function ∘ coordinateChart.chart.symm) point index •
          coordinateChart.coordinateVector index (coordinateChart.chart.symm point) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let basis := coordinateChart.coordinateBasis hpoint
  have hrepr (index : SpatialIndex) :
      basis.repr (data.gradient function (coordinateChart.chart.symm point)) index =
        coordinateGradient (coordinateChart.metricInCoordinates data)
          (function ∘ coordinateChart.chart.symm) point index := by
    rw [congrFun (MetricContraction.basis_repr_eq_inverse_gram basis
      (data.gradient function (coordinateChart.chart.symm point))) index]
    rw [coordinateChart.gram_coordinateBasis data hpoint]
    simp only [Matrix.mulVec, dotProduct, coordinateGradient, basis,
      ← coordinateChart.coordinateVector_eq_basis]
    apply Finset.sum_congr rfl
    intro other _
    change (coordinateChart.metricInCoordinates data point)⁻¹ index other *
      data.metric.inner (coordinateChart.chart.symm point)
        (data.gradient function (coordinateChart.chart.symm point))
        (coordinateChart.coordinateVector other (coordinateChart.chart.symm point)) = _
    rw [data.gradient_pairing, coordinateChart.coordinateVector_derivative other hpoint hdifferentiable]
  rw [← basis.sum_repr (data.gradient function (coordinateChart.chart.symm point))]
  simp only [hrepr, basis, ← coordinateChart.coordinateVector_eq_basis]

theorem gradientNorm_sq_eq_coordinate_inner_at
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : M → ℝ) {point : SpatialPoint} (hpoint : point ∈ coordinateChart.chart.target)
    (hdifferentiable : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (coordinateChart.chart.symm point)) :
    data.tangentNorm (coordinateChart.chart.symm point)
        (data.gradient function (coordinateChart.chart.symm point)) ^ 2 =
      ⟪coordinatePrincipal (coordinateChart.metricInCoordinates data) point
        (gradient (function ∘ coordinateChart.chart.symm) point),
        gradient (function ∘ coordinateChart.chart.symm) point⟫ := by
  rw [data.tangentNorm_sq, data.gradient_pairing,
    coordinateChart.gradient_eq_coordinates_at data function hpoint hdifferentiable]
  simp only [map_sum, map_smul, smul_eq_mul]
  simp_rw [coordinateChart.coordinateVector_derivative _ hpoint hdifferentiable]
  simp only [coordinateGradient, Finset.sum_mul, PiLp.inner_apply, Real.inner_apply,
    coordinatePrincipal, Elliptic.matrixCLM_apply, gradient_coordinate_apply, Finset.sum_mul]

theorem regularized_source_coordinate_growth_at
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function drift regularizer forcing : M → ℝ) {point : SpatialPoint}
    (hpoint : point ∈ coordinateChart.chart.target)
    (hdifferentiable : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (coordinateChart.chart.symm point)) :
    |Real.sqrt ((coordinateChart.metricInCoordinates data point).det) *
      data.regularizedLaplacianSource function drift regularizer forcing (coordinateChart.chart.symm point)| ≤
      |Real.sqrt ((coordinateChart.metricInCoordinates data point).det) * drift (coordinateChart.chart.symm point)| *
        Real.sqrt ‖coordinatePrincipal (coordinateChart.metricInCoordinates data) point‖ *
          ‖gradient (function ∘ coordinateChart.chart.symm) point‖ +
      |Real.sqrt ((coordinateChart.metricInCoordinates data point).det)| *
        (|drift (coordinateChart.chart.symm point)| * |regularizer (coordinateChart.chart.symm point)| +
          |forcing (coordinateChart.chart.symm point)|) := by
  have hgradient : data.tangentNorm (coordinateChart.chart.symm point)
      (data.gradient function (coordinateChart.chart.symm point)) ≤
        Real.sqrt ‖coordinatePrincipal (coordinateChart.metricInCoordinates data) point‖ *
          ‖gradient (function ∘ coordinateChart.chart.symm) point‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [coordinateChart.gradientNorm_sq_eq_coordinate_inner_at data function hpoint hdifferentiable,
      mul_pow, Real.sq_sqrt (norm_nonneg _)]
    exact (real_inner_le_norm _ _).trans (by
      simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_right
        ((coordinatePrincipal (coordinateChart.metricInCoordinates data) point).le_opNorm
          (gradient (function ∘ coordinateChart.chart.symm) point)) (norm_nonneg _))
  have hregularized := data.regularizedGradientNorm_le function regularizer (coordinateChart.chart.symm point)
  have hnormNonneg : 0 ≤ data.regularizedGradientNorm function regularizer (coordinateChart.chart.symm point) :=
    Real.sqrt_nonneg _
  have hsource : |data.regularizedLaplacianSource function drift regularizer forcing (coordinateChart.chart.symm point)| ≤
      |drift (coordinateChart.chart.symm point)| *
        (data.tangentNorm (coordinateChart.chart.symm point)
          (data.gradient function (coordinateChart.chart.symm point)) +
            |regularizer (coordinateChart.chart.symm point)|) + |forcing (coordinateChart.chart.symm point)| := by
    unfold SmoothInitialData.regularizedLaplacianSource
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hnormNonneg]
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using hregularized) (abs_nonneg _)) _
  rw [abs_mul]
  calc
    _ ≤ |Real.sqrt ((coordinateChart.metricInCoordinates data point).det)| *
        (|drift (coordinateChart.chart.symm point)| *
          (data.tangentNorm (coordinateChart.chart.symm point)
            (data.gradient function (coordinateChart.chart.symm point)) +
              |regularizer (coordinateChart.chart.symm point)|) + |forcing (coordinateChart.chart.symm point)|) :=
      mul_le_mul_of_nonneg_left hsource (abs_nonneg _)
    _ ≤ |Real.sqrt ((coordinateChart.metricInCoordinates data point).det)| *
        (|drift (coordinateChart.chart.symm point)| *
          (Real.sqrt ‖coordinatePrincipal (coordinateChart.metricInCoordinates data) point‖ *
            ‖gradient (function ∘ coordinateChart.chart.symm) point‖ +
              |regularizer (coordinateChart.chart.symm point)|) + |forcing (coordinateChart.chart.symm point)|) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left hgradient _)
          (abs_nonneg _)) _) (abs_nonneg _)
    _ = _ := by rw [abs_mul]; ring

theorem exists_scaled_regularized_cutoff_energy_bound
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (drift regularizer forcing : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (cutoff : SpatialPoint → ℝ) (hcutoff : ContDiff ℝ 2 cutoff)
    (hsupport : HasCompactSupport cutoff) (hnonempty : (tsupport cutoff).Nonempty)
    (htarget : tsupport cutoff ⊆ coordinateChart.chart.target) :
    ∃ ellipticity > (0 : ℝ), ∃ valueConstant ≥ (0 : ℝ), ∃ cutoffConstant ≥ (0 : ℝ),
      ∃ forcingConstant ≥ (0 : ℝ), ∀ function : M → ℝ, ∀ scale : ℝ, |scale| ≤ 1 →
      (∀ point ∈ tsupport cutoff,
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (coordinateChart.chart.symm point)) →
      (∀ point ∈ tsupport cutoff,
        -data.laplacian function (coordinateChart.chart.symm point) =
          data.regularizedLaplacianSource function drift (fun other => scale * regularizer other)
            (fun other => scale * forcing other) (coordinateChart.chart.symm point)) →
      ellipticity / 2 *
          (∫ point, cutoff point ^ 2 * ‖gradient (function ∘ coordinateChart.chart.symm) point‖ ^ 2) ≤
        valueConstant * (∫ point, cutoff point ^ 2 * (function (coordinateChart.chart.symm point)) ^ 2) +
        cutoffConstant *
          (∫ point, (function (coordinateChart.chart.symm point)) ^ 2 * ‖gradient cutoff point‖ ^ 2) +
        forcingConstant * (∫ point, cutoff point ^ 2) := by
  let metric := coordinateChart.metricInCoordinates data
  have hmetric : ∀ point ∈ tsupport cutoff, ContDiffAt ℝ ∞ metric point :=
    fun point hpoint => coordinateChart.metricInCoordinates_contDiffAt data (htarget hpoint)
  have hpositive : ∀ point ∈ tsupport cutoff, (metric point).PosDef :=
    fun point hpoint => coordinateChart.metricInCoordinates_posDef data (htarget hpoint)
  obtain ⟨ellipticity, hellipticity, fluxBound, hfluxNonnegative, helliptic, hflux⟩ :=
    exists_weighted_principal_bounds_on_compact metric (tsupport cutoff) hsupport hnonempty hmetric hpositive
  have hinverse : ContinuousOn (fun point => (metric point)⁻¹) (tsupport cutoff) := by
    intro point hpoint
    exact (contDiffAt_tensor_inverse (hmetric point hpoint)
      (hpositive point hpoint).det_pos.ne').continuousAt.continuousWithinAt
  have hmatrix : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hprincipal : ContinuousOn (coordinatePrincipal metric) (tsupport cutoff) :=
    hmatrix.comp_continuousOn hinverse
  have hdensity : ContinuousOn (fun point => Real.sqrt (metric point).det) (tsupport cutoff) := by
    intro point hpoint
    exact ((contDiffAt_tensor_det (fun i j =>
      (tensorEntryMap i j).contDiff.contDiffAt.comp point (hmetric point hpoint))).sqrt
        (hpositive point hpoint).det_pos.ne').continuousAt.continuousWithinAt
  have hdriftCoordinate : ContinuousOn (drift ∘ coordinateChart.chart.symm) (tsupport cutoff) :=
    (hdrift.comp_continuousOn coordinateChart.chart.symm.continuousOn).mono htarget
  have hregularizerCoordinate : ContinuousOn (regularizer ∘ coordinateChart.chart.symm) (tsupport cutoff) :=
    (hregularizer.comp_continuousOn coordinateChart.chart.symm.continuousOn).mono htarget
  have hforcingCoordinate : ContinuousOn (forcing ∘ coordinateChart.chart.symm) (tsupport cutoff) :=
    (hforcing.comp_continuousOn coordinateChart.chart.symm.continuousOn).mono htarget
  let driftWeight := fun point => |Real.sqrt (metric point).det * drift (coordinateChart.chart.symm point)| *
    Real.sqrt ‖coordinatePrincipal metric point‖
  let forcingWeight := fun point => |Real.sqrt (metric point).det| *
    (|drift (coordinateChart.chart.symm point)| * |regularizer (coordinateChart.chart.symm point)| +
      |forcing (coordinateChart.chart.symm point)|)
  have hdriftWeight : ContinuousOn driftWeight (tsupport cutoff) :=
    (hdensity.mul hdriftCoordinate).abs.mul hprincipal.norm.sqrt
  have hforcingWeight : ContinuousOn forcingWeight (tsupport cutoff) :=
    hdensity.abs.mul ((hdriftCoordinate.abs.mul hregularizerCoordinate.abs).add hforcingCoordinate.abs)
  obtain ⟨driftBound, hdriftBound⟩ := hsupport.exists_bound_of_continuousOn hdriftWeight
  obtain ⟨forcingBound, hforcingBound⟩ := hsupport.exists_bound_of_continuousOn hforcingWeight
  let B := max 0 driftBound
  let F := max 0 forcingBound
  have hB : 0 ≤ B := le_max_left _ _
  have hF : 0 ≤ F := le_max_left _ _
  have hBbound (point : SpatialPoint) (hpoint : point ∈ tsupport cutoff) : driftWeight point ≤ B := by
    have hnorm : |driftWeight point| ≤ driftBound := by
      simpa only [Real.norm_eq_abs] using hdriftBound point hpoint
    exact (le_abs_self _).trans (hnorm.trans (le_max_right _ _))
  have hFbound (point : SpatialPoint) (hpoint : point ∈ tsupport cutoff) : forcingWeight point ≤ F := by
    have hnorm : |forcingWeight point| ≤ forcingBound := by
      simpa only [Real.norm_eq_abs] using hforcingBound point hpoint
    exact (le_abs_self _).trans (hnorm.trans (le_max_right _ _))
  refine ⟨ellipticity, hellipticity, B ^ 2 / ellipticity + 1 / 2, by positivity,
    4 * fluxBound ^ 2 / ellipticity, by positivity, F ^ 2 / 2, by positivity, ?_⟩
  intro function scale hscale hfunction hequation
  have hfunctionCoordinate : ∀ point ∈ tsupport cutoff,
      ContDiffAt ℝ 2 (function ∘ coordinateChart.chart.symm) point :=
    fun point hpoint => coordinateChart.scalar_contDiffAt_of_contMDiffAt_two function
      (htarget hpoint) (hfunction point hpoint)
  let source := fun point => data.regularizedLaplacianSource function drift
    (fun other => scale * regularizer other) (fun other => scale * forcing other)
    (coordinateChart.chart.symm point)
  have hsource : ContinuousOn source (tsupport cutoff) := by
    intro point hpoint
    have hregular := hfunction point hpoint
    have hgradient := data.gradient_contMDiffAt_one hregular
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
      ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
    have hnorm : ContinuousAt (fun other => data.tangentNorm other (data.gradient function other))
        (coordinateChart.chart.symm point) := by
      have hsquare := (hgradient.inner_bundle hgradient).continuousAt.sqrt
      change ContinuousAt (fun other => Real.sqrt (data.metric.inner other
        (data.gradient function other) (data.gradient function other))) _
      convert hsquare using 1
      funext other
      rfl
    have hregularizerAt : ContinuousAt (fun other => scale * regularizer other)
        (coordinateChart.chart.symm point) := (continuous_const.mul hregularizer).continuousAt
    have hforceAt : ContinuousAt (fun other => scale * forcing other)
        (coordinateChart.chart.symm point) := (continuous_const.mul hforcing).continuousAt
    have hsourceAt : ContinuousAt
        (data.regularizedLaplacianSource function drift
          (fun other => scale * regularizer other) (fun other => scale * forcing other))
        (coordinateChart.chart.symm point) :=
      (hdrift.continuousAt.mul ((hnorm.pow 2).add (hregularizerAt.pow 2)).sqrt).add hforceAt
    exact (hsourceAt.comp_of_eq
      ((coordinateChart.chart.symm.continuousOn point (htarget hpoint)).continuousAt
        (coordinateChart.chart.open_target.mem_nhds (htarget hpoint))) rfl).continuousWithinAt
  apply coordinate_equation_cutoff_energy metric (function ∘ coordinateChart.chart.symm) source cutoff
    hfunctionCoordinate hcutoff hsupport hmetric
    (fun point hpoint => (hpositive point hpoint).det_pos)
    (coordinateChart.metricInCoordinates_symmetric data) hsource
    (fun point hpoint => by
      rw [← coordinateChart.laplacian_eq_coordinates_of_contMDiffAt_two data function
        (htarget hpoint) (hfunction point hpoint)]
      exact hequation point hpoint)
    hellipticity B fluxBound F hF helliptic hflux
  intro point hpoint
  have hgrowth := coordinateChart.regularized_source_coordinate_growth_at data function drift
    (fun other => scale * regularizer other) (fun other => scale * forcing other) (htarget hpoint)
    ((hfunction point hpoint).mdifferentiableAt (by norm_num))
  have hforcingWeightNonnegative : 0 ≤ forcingWeight point := by dsimp [forcingWeight]; positivity
  have hscaledWeight : |Real.sqrt (metric point).det| *
      (|drift (coordinateChart.chart.symm point)| * |scale * regularizer (coordinateChart.chart.symm point)| +
        |scale * forcing (coordinateChart.chart.symm point)|) ≤ F := by
    calc
      _ = |scale| * forcingWeight point := by simp only [forcingWeight, abs_mul]; ring
      _ ≤ 1 * forcingWeight point := mul_le_mul_of_nonneg_right hscale hforcingWeightNonnegative
      _ ≤ F := by simpa only [one_mul] using hFbound point hpoint
  exact hgrowth.trans (add_le_add
    (by
      change driftWeight point * ‖gradient (function ∘ coordinateChart.chart.symm) point‖ ≤ _
      exact mul_le_mul_of_nonneg_right (hBbound point hpoint) (norm_nonneg _)) hscaledWeight)

end SmoothCoordinateChart

end

end JSPPenrose
