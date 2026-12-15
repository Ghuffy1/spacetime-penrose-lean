/-
The differentiated testing argument adapts
EllipticPdes/Regularity/DifferentiatedWkInfty.lean,
copyright (c) 2026 Alejandro Soto Franco, Apache 2.0,
at revision c47acceaf985f59e1cf3257ffea077a73ea99dae.
-/

module

public import JSPPenrose.ReflectedScalarWeakSolution
public import EllipticPdes.Regularity.DifferentiatedWkInfty
public import EllipticPdes.Regularity.WeakDerivOnSymm

/-!
Differentiate a local divergence equation in a chosen direction when the
first coefficient derivative agrees locally with a globally bounded field
having bounded weak derivatives. This permits smooth upper-side coefficients
whose reflected second normal derivatives need not be bounded.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology NNReal ENNReal

namespace JSPPenrose.BoundaryH3

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

variable {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}

theorem weakBddPair_of_lipschitz
    (direction : Fin dimension) {function : EuclideanSpace ℝ (Fin dimension) → ℝ}
    {constant : ℝ≥0} (hfunction : LipschitzWith constant function)
    (hbound : ∃ bound : ℝ, ∀ᵐ point ∂volume, |function point| ≤ bound) :
    WeakBddPair direction function (partialD direction function) := by
  refine ⟨hfunction.continuous.measurable, ?_, ?_, hbound, ?_⟩
  · exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single direction (1 : ℝ))).continuous.measurable).comp
      (measurable_fderiv ℝ function)
  · intro test htest hsupport
    obtain ⟨testConstant, htestLipschitz⟩ :=
      ContDiff.lipschitzWith_of_hasCompactSupport hsupport htest (by simp)
    have h := hfunction.integral_lineDeriv_mul_eq htestLipschitz hsupport
      (EuclideanSpace.single direction (1 : ℝ)) (μ := volume)
    have hequal : (fun point => lineDeriv ℝ function point (EuclideanSpace.single direction (1 : ℝ)) * test point)
        =ᵐ[volume] (fun point => partialD direction function point * test point) := by
      filter_upwards [hfunction.ae_differentiableAt (μ := volume)] with point hpoint
      rw [hpoint.lineDeriv_eq_fderiv]
      rfl
    rw [integral_congr_ae hequal] at h
    have htestDerivative (point : EuclideanSpace ℝ (Fin dimension)) :
        lineDeriv ℝ test point (-EuclideanSpace.single direction (1 : ℝ)) = -partialD direction test point := by
      rw [(htest.differentiable (by simp) point).lineDeriv_eq_fderiv, map_neg]
      rfl
    simp only [htestDerivative, neg_mul, integral_neg] at h
    have hcommute : (∫ point, function point * partialD direction test point) =
        ∫ point, partialD direction test point * function point :=
      integral_congr_ae (Eventually.of_forall fun point => mul_comm _ _)
    rw [hcommute]
    linarith only [h]
  · refine ⟨constant, Eventually.of_forall fun point => ?_⟩
    have hnorm := norm_fderiv_le_of_lipschitz ℝ hfunction (x₀ := point)
    have hle := (fderiv ℝ function point).le_opNorm (EuclideanSpace.single direction (1 : ℝ))
    simp only [PiLp.norm_single, norm_one, mul_one] at hle
    change |partialD direction function point| ≤ _
    simpa only [partialD, Real.norm_eq_abs] using hle.trans hnorm

theorem weak_hessian_symmetric_on_open (hregion : IsOpen region)
    (function : L2D region) (gradient : Fin dimension → L2D region)
    (hessian : Fin dimension → Fin dimension → L2D region)
    (hgradient : ∀ index, HasWeakDerivOn region index function (gradient index))
    (hhessian : ∀ first second, HasWeakDerivOn region first (gradient second) (hessian first second)) :
    ∀ first second, hessian first second = hessian second first := by
  intro first second
  have hintegrable (value : L2D region) : LocallyIntegrableOn value region volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp value).locallyIntegrable (by norm_num))
  have hequal : (hessian first second : EuclideanSpace ℝ (Fin dimension) → ℝ)
      =ᵐ[volume.restrict region] hessian second first := by
    apply EllipticPdes.ae_eq_of_forall_integral_smul_eq (Ω := ⟨region, hregion⟩)
      (hintegrable _) (hintegrable _)
    intro test htest hsupport hsubset
    have hfirstTest := isTest_partialD htest hsupport hsubset first
    have hsecondTest := isTest_partialD htest hsupport hsubset second
    have h1 := hhessian first second test htest hsupport hsubset
    have h2 := hhessian second first test htest hsupport hsubset
    have h3 := hgradient second (partialD first test)
      hfirstTest.1 hfirstTest.2.1 hfirstTest.2.2
    have h4 := hgradient first (partialD second test)
      hsecondTest.1 hsecondTest.2.1 hsecondTest.2.2
    rw [partialD_partialD_swap htest first second] at h3
    have htestIntegral (value : L2D region) :
        (∫ point, test point • value point) = ∫ point in region, value point * test point := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := region) (fun point hpoint => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (hsubset h)), zero_smul])]
      exact integral_congr_ae (Eventually.of_forall fun point => by simp only [smul_eq_mul]; ring)
    rw [htestIntegral, htestIntegral]
    linarith
  exact Lp.ext hequal

theorem integral_weighted_partialD_eq_of_local_derivative
    (operator : FullEllipticOp dimension) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (direction row column : Fin dimension)
    (derivative : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (hderivative : coeffDa operator.toEllipticCoeff direction row column =ᵐ[volume.restrict region] derivative)
    {function functionDerivative : L2D region}
    (hfunction : HasWeakDerivOn region direction function functionDerivative)
    {test : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (htest : ContDiff ℝ (⊤ : ℕ∞) test) (hsupport : HasCompactSupport test)
    (hregion : tsupport test ⊆ region) :
    (∫ point in region, operator.a point row column * function point * partialD direction test point) =
      -(∫ point in region, (derivative point * function point +
        operator.a point row column * functionDerivative point) * test point) := by
  have hpair : WeakBddPair direction (fun point => operator.a point row column)
      (coeffDa operator.toEllipticCoeff direction row column) :=
    ⟨operator.measurable row column, measurable_coeffDa _ _ _ _,
      hoperator.hasWeakPartial direction row column, ⟨operator.Λ, operator.bdd row column⟩,
      ⟨hoperator.A1, Eventually.of_forall fun point => hoperator.abs_da_le direction row column point⟩⟩
  refine (hpair.integral_mul_partialD_eq hfunction htest hsupport hregion).trans ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [hderivative] with point hpoint
  rw [hpoint]

theorem differentiated_localWeakSol
    (operator : FullEllipticOp dimension) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (direction : Fin dimension)
    (firstCoefficient secondCoefficient : Fin dimension → Fin dimension → EuclideanSpace ℝ (Fin dimension) → ℝ)
    (hfirst : ∀ row column, coeffDa operator.toEllipticCoeff direction row column
      =ᵐ[volume.restrict region] firstCoefficient row column)
    (hsecond : ∀ row column, WeakBddPair column (firstCoefficient row column) (secondCoefficient row column))
    (function : L2D region) (gradient : Fin dimension → L2D region)
    (hessian : Fin dimension → Fin dimension → L2D region)
    (source sourceDerivative : L2D region)
    (hgradient : ∀ index, HasWeakDerivOn region index function (gradient index))
    (hhessian : ∀ first second, HasWeakDerivOn region first (gradient second) (hessian first second))
    (hsymmetric : ∀ first second, hessian first second = hessian second first)
    (hsource : HasWeakDerivOn region direction source sourceDerivative)
    (hsolution : LocalWeakSol region operator.a operator.b operator.c source function
      (fun index => gradient index)) :
    LocalWeakSol region operator.a operator.b operator.c
      (fun point => sourceDerivative point + ∑ row, ∑ column,
        (secondCoefficient row column point * gradient row point +
          firstCoefficient row column point * hessian column row point))
      (gradient direction) (fun index => hessian index direction) := by
  intro test htest hsupport hregion
  have htested := hsolution (partialD direction test) (contDiff_partialD htest direction)
    (hasCompactSupport_partialD hsupport direction) ((tsupport_partialD_subset direction test).trans hregion)
  have hprincipal (row column : Fin dimension) :
      (∫ point in region, operator.a point row column * gradient row point *
        partialD column (partialD direction test) point) =
      -((∫ point in region, firstCoefficient row column point * gradient row point * partialD column test point) +
        ∫ point in region, operator.a point row column * hessian direction row point * partialD column test point) := by
    obtain ⟨hpartial, hpartialSupport, hpartialRegion⟩ := isTest_partialD htest hsupport hregion column
    rw [← partialD_partialD_swap htest column direction]
    rw [integral_weighted_partialD_eq_of_local_derivative operator hoperator direction row column
      (firstCoefficient row column) (hfirst row column) (hhessian direction row)
      hpartial hpartialSupport hpartialRegion]
    rw [← integral_add
      (integrable_coeff_mul_testFn (hsecond row column).measurable (hsecond row column).bdd
        (gradient row) hpartial hpartialSupport)
      (integrable_coeff_mul_testFn (operator.measurable row column) ⟨operator.Λ, operator.bdd row column⟩
        (hessian direction row) hpartial hpartialSupport)]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun point => by ring)
  have hcommutator (row column : Fin dimension) :
      (∫ point in region, firstCoefficient row column point * gradient row point * partialD column test point) =
      -(∫ point in region, (secondCoefficient row column point * gradient row point +
        firstCoefficient row column point * hessian column row point) * test point) :=
    (hsecond row column).integral_mul_partialD_eq (hhessian column row) htest hsupport hregion
  have hsourceIdentity := hsource test htest hsupport hregion
  simp only [htransport, hzeroth, zero_mul, integral_zero, Finset.sum_const_zero,
    add_zero] at htested ⊢
  simp_rw [hprincipal, hcommutator, neg_add_rev, neg_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib] at htested
  have hsumIntegrable (row column : Fin dimension) : Integrable
      (fun point => (secondCoefficient row column point * gradient row point +
        firstCoefficient row column point * hessian column row point) * test point)
      (volume.restrict region) := by
    have h1 := integrable_coeff_mul_testFn (hsecond row column).measurable_deriv
      (hsecond row column).bdd_deriv (gradient row) htest hsupport
    have h2 := integrable_coeff_mul_testFn (hsecond row column).measurable
      (hsecond row column).bdd (hessian column row) htest hsupport
    have hsum : Integrable
        (fun point => secondCoefficient row column point * gradient row point * test point +
          firstCoefficient row column point * hessian column row point * test point)
        (volume.restrict region) := by
      convert h1.add h2 using 1
    simpa only [add_mul] using hsum
  have hrhs : (∫ point in region,
      (sourceDerivative point + ∑ row, ∑ column,
        (secondCoefficient row column point * gradient row point +
          firstCoefficient row column point * hessian column row point)) * test point) =
      (∫ point in region, sourceDerivative point * test point) +
        ∑ row, ∑ column, ∫ point in region,
          (secondCoefficient row column point * gradient row point +
            firstCoefficient row column point * hessian column row point) * test point := by
    calc
      _ = ∫ point in region, sourceDerivative point * test point +
          ∑ row, ∑ column,
            (secondCoefficient row column point * gradient row point +
              firstCoefficient row column point * hessian column row point) * test point := by
        apply integral_congr_ae
        exact Eventually.of_forall fun point => by simp only [add_mul, Finset.sum_mul]
      _ = (∫ point in region, sourceDerivative point * test point) +
          ∫ point in region, ∑ row, ∑ column,
            (secondCoefficient row column point * gradient row point +
              firstCoefficient row column point * hessian column row point) * test point :=
        integral_add (integrable_mul_testFn sourceDerivative htest hsupport)
          (integrable_finsetSum _ (fun row _ =>
            integrable_finsetSum _ (fun column _ => hsumIntegrable row column)))
      _ = _ := by
        congr 1
        rw [integral_finsetSum _ (fun row _ =>
          integrable_finsetSum _ (fun column _ => hsumIntegrable row column))]
        apply Finset.sum_congr rfl
        intro row _
        exact integral_finsetSum _ (fun column _ => hsumIntegrable row column)
  rw [hrhs]
  simp_rw [hsymmetric direction] at htested
  linarith

theorem exists_differentiated_isLocalWeakSolution
    (hregion : IsOpen region)
    (operator : FullEllipticOp dimension) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (direction : Fin dimension)
    (firstCoefficient secondCoefficient : Fin dimension → Fin dimension → EuclideanSpace ℝ (Fin dimension) → ℝ)
    (hfirst : ∀ row column, coeffDa operator.toEllipticCoeff direction row column
      =ᵐ[volume.restrict region] firstCoefficient row column)
    (hsecond : ∀ row column, WeakBddPair column (firstCoefficient row column) (secondCoefficient row column))
    (firstBound secondBound : ℝ)
    (hfirstBound : ∀ row column, ∀ᵐ point ∂volume, |firstCoefficient row column point| ≤ firstBound)
    (hsecondBound : ∀ row column, ∀ᵐ point ∂volume, |secondCoefficient row column point| ≤ secondBound)
    (function : L2D region) (gradient : Fin dimension → L2D region)
    (hessian : Fin dimension → Fin dimension → L2D region)
    (source sourceDerivative : L2D region)
    (hgradient : ∀ index, HasWeakDerivOn region index function (gradient index))
    (hhessian : ∀ first second, HasWeakDerivOn region first (gradient second) (hessian first second))
    (hsource : HasWeakDerivOn region direction source sourceDerivative)
    (hsolution : LocalWeakSol region operator.a operator.b operator.c source function
      (fun index => gradient index)) :
    ∃ differentiatedSource : L2D region,
      differentiatedSource =ᵐ[volume.restrict region] (fun point => sourceDerivative point +
        ∑ row, ∑ column, (secondCoefficient row column point * gradient row point +
          firstCoefficient row column point * hessian column row point)) ∧
      ‖differentiatedSource‖ ≤ ‖sourceDerivative‖ +
        ∑ row, ∑ column, (secondBound * ‖gradient row‖ + firstBound * ‖hessian column row‖) ∧
      IsLocalWeakSolution operator region
        (WithLp.toLp 2 (Fin.cons (gradient direction) (fun index => hessian index direction)) : H1amb region)
        differentiatedSource := by
  let term (row column : Fin dimension) : L2D region :=
    mulCoeffL (hsecond row column).measurable_deriv
      (ae_restrict_of_ae (hsecondBound row column)) (gradient row) +
    mulCoeffL (hsecond row column).measurable
      (ae_restrict_of_ae (hfirstBound row column)) (hessian column row)
  let differentiatedSource : L2D region := sourceDerivative + ∑ row, ∑ column, term row column
  have hterm (row column : Fin dimension) : term row column =ᵐ[volume.restrict region]
      (fun point => secondCoefficient row column point * gradient row point +
        firstCoefficient row column point * hessian column row point) := by
    filter_upwards [Lp.coeFn_add
      (mulCoeffL (hsecond row column).measurable_deriv
        (ae_restrict_of_ae (hsecondBound row column)) (gradient row))
      (mulCoeffL (hsecond row column).measurable
        (ae_restrict_of_ae (hfirstBound row column)) (hessian column row)),
      mulCoeffL_coeFn (hsecond row column).measurable_deriv
        (ae_restrict_of_ae (hsecondBound row column)) (gradient row),
      mulCoeffL_coeFn (hsecond row column).measurable
        (ae_restrict_of_ae (hfirstBound row column)) (hessian column row)] with point hadd hfirst hsecond
    dsimp only [term]
    rw [hadd, Pi.add_apply, hfirst, hsecond]
  have hsum : (∑ row, ∑ column, term row column : L2D region) =ᵐ[volume.restrict region]
      (fun point => ∑ row, ∑ column,
        (secondCoefficient row column point * gradient row point +
          firstCoefficient row column point * hessian column row point)) := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun row => ∑ column, term row column),
      ae_all_iff.mpr (fun row => Lp.coeFn_finsetSum Finset.univ (term row)),
      ae_all_iff.mpr (fun row => ae_all_iff.mpr (fun column => hterm row column))] with point houter hinner hterms
    rw [houter]
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro row _
    rw [hinner row]
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    exact fun column _ => hterms row column
  have hsourceRep : differentiatedSource =ᵐ[volume.restrict region]
      (fun point => sourceDerivative point + ∑ row, ∑ column,
        (secondCoefficient row column point * gradient row point +
          firstCoefficient row column point * hessian column row point)) := by
    filter_upwards [Lp.coeFn_add sourceDerivative (∑ row, ∑ column, term row column), hsum] with point hadd hsum
    dsimp only [differentiatedSource]
    rw [hadd, Pi.add_apply, hsum]
  refine ⟨differentiatedSource, hsourceRep, ?_, ?_⟩
  · calc
      ‖differentiatedSource‖ ≤ ‖sourceDerivative‖ + ‖∑ row, ∑ column, term row column‖ := norm_add_le _ _
      _ ≤ ‖sourceDerivative‖ + ∑ row, ∑ column, ‖term row column‖ := by
        apply add_le_add le_rfl
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun row _ => norm_sum_le _ _)
      _ ≤ _ := by
        apply add_le_add le_rfl
        apply Finset.sum_le_sum
        intro row _
        apply Finset.sum_le_sum
        intro column _
        exact (norm_add_le _ _).trans (add_le_add
          (norm_mulCoeffL_le (hsecond row column).measurable_deriv
            (ae_restrict_of_ae (hsecondBound row column)) (gradient row))
          (norm_mulCoeffL_le (hsecond row column).measurable
            (ae_restrict_of_ae (hfirstBound row column)) (hessian column row)))
  · have hderivativeWeak : HasWeakGradOn region (gradient direction)
        (fun index => hessian index direction) := by
      intro test htest hsupport hsubset index
      exact hhessian index direction test htest hsupport hsubset
    have hlocal := differentiated_localWeakSol operator hoperator htransport hzeroth direction
      firstCoefficient secondCoefficient hfirst hsecond function gradient hessian source sourceDerivative
      hgradient hhessian (weak_hessian_symmetric_on_open hregion function gradient hessian hgradient hhessian)
      hsource hsolution
    have hsourceLocal : LocalWeakSol region operator.a operator.b operator.c differentiatedSource
        (gradient direction) (fun index => hessian index direction) := by
      intro test htest hsupport hsubset
      have h := hlocal test htest hsupport hsubset
      have hequal : (∫ point in region, differentiatedSource point * test point) =
          ∫ point in region, (sourceDerivative point + ∑ row, ∑ column,
            (secondCoefficient row column point * gradient row point +
              firstCoefficient row column point * hessian column row point)) * test point := by
        apply integral_congr_ae
        filter_upwards [hsourceRep] with point hpoint
        rw [hpoint]
      exact h.trans hequal.symm
    have hpackage := isLocalWeakSolution_of_localWeakSol operator (Lp.memLp (gradient direction))
      (fun index => Lp.memLp (hessian index direction)) (Lp.memLp differentiatedSource)
      hderivativeWeak hsourceLocal
    have hsame (value : L2D region) : (Lp.memLp value).toLp value = value := by
      apply Lp.ext
      exact (Lp.memLp value).coeFn_toLp
    simpa only [hsame] using hpackage

end JSPPenrose.BoundaryH3
