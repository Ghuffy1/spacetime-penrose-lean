module

public import JSPPenrose.ReflectedScalarWeakSolution
public import EllipticPdes.Regularity.DifferentiatedWkInfty
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
The divergence equation of an H2 weak solution holds almost everywhere
in its expanded form. The second derivatives are actual weak derivatives
of the first derivative fields. No classical second differentiability
is required.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal ContDiff

namespace JSPPenrose.BoundaryH3

open EllipticPdes.Sobolev EllipticPdes.Regularity

variable {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}

theorem memLp_bounded_weight_mul (weight : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (hmeasurable : Measurable weight) {bound : ℝ}
    (hbound : ∀ᵐ point ∂volume, |weight point| ≤ bound) (function : L2D region) :
    MemLp (fun point => weight point * function point) 2 (volume.restrict region) := by
  exact (Lp.memLp (mulCoeffL hmeasurable (ae_restrict_of_ae hbound) function)).ae_eq
    (mulCoeffL_coeFn hmeasurable (ae_restrict_of_ae hbound) function)

theorem weak_equation_expanded_ae
    (hregion : IsOpen region)
    (operator : FullEllipticOp dimension) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (function source : L2D region) (gradient : Fin dimension → L2D region)
    (hessian : Fin dimension → Fin dimension → L2D region)
    (hhessian : ∀ first second,
      HasWeakDerivOn region first (gradient second) (hessian first second))
    (hsolution : LocalWeakSol region operator.a (fun _ _ => 0) (fun _ => 0)
      source function (fun index => gradient index)) :
    ∀ᵐ point ∂(volume.restrict region), source point +
      ∑ row, ∑ column,
        (coeffDa operator.toEllipticCoeff column row column point * gradient row point +
          operator.a point row column * hessian column row point) = 0 := by
  let term (row column : Fin dimension) (point : EuclideanSpace ℝ (Fin dimension)) :=
    coeffDa operator.toEllipticCoeff column row column point * gradient row point +
      operator.a point row column * hessian column row point
  let residual (point : EuclideanSpace ℝ (Fin dimension)) :=
    source point + ∑ row, ∑ column, term row column point
  have hpair (row column : Fin dimension) :
      WeakBddPair column (fun point => operator.a point row column)
        (coeffDa operator.toEllipticCoeff column row column) :=
    ⟨operator.measurable row column, measurable_coeffDa _ _ _ _,
      hoperator.hasWeakPartial column row column, ⟨operator.Λ, operator.bdd row column⟩,
      ⟨hoperator.A1, Eventually.of_forall fun point =>
        hoperator.abs_da_le column row column point⟩⟩
  have htermMem (row column : Fin dimension) :
      MemLp (term row column) 2 (volume.restrict region) :=
    (memLp_bounded_weight_mul _ (hpair row column).measurable_deriv
      (Eventually.of_forall fun point => hoperator.abs_da_le column row column point)
      (gradient row)).add
      (memLp_bounded_weight_mul _ (hpair row column).measurable
        (operator.bdd row column) (hessian column row))
  have hsumMem : MemLp (fun point => ∑ row, ∑ column, term row column point)
      2 (volume.restrict region) := by
    apply memLp_finsetSum Finset.univ
    intro row _
    exact memLp_finsetSum Finset.univ (fun column _ => htermMem row column)
  have hresidualMem : MemLp residual 2 (volume.restrict region) :=
    (Lp.memLp source).add hsumMem
  have hresidualLocal : LocallyIntegrableOn residual region volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      (hresidualMem.locallyIntegrable (by norm_num))
  have htestZero : ∀ test : EuclideanSpace ℝ (Fin dimension) → ℝ,
      ContDiff ℝ (∞ : ℕ∞ω) test → HasCompactSupport test → tsupport test ⊆ region →
        (∫ point, test point • residual point) = 0 := by
    intro test htest hsupport hsubset
    have htestMem : MemLp test 2 (volume.restrict region) :=
      (htest.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hsupport).restrict region
    have htermIntegrable (row column : Fin dimension) :
        Integrable (fun point => term row column point * test point) (volume.restrict region) :=
      (htermMem row column).integrable_mul htestMem
    have hsourceIntegrable : Integrable (fun point => source point * test point)
        (volume.restrict region) := (Lp.memLp source).integrable_mul htestMem
    have hsumIntegrable : Integrable
        (fun point => ∑ row, ∑ column, term row column point * test point)
        (volume.restrict region) :=
      integrable_finsetSum _ (fun row _ => integrable_finsetSum _
        (fun column _ => htermIntegrable row column))
    have hsumIntegral : (∫ point in region, ∑ row, ∑ column, term row column point * test point) =
        ∑ row, ∑ column, ∫ point in region, term row column point * test point := by
      rw [integral_finsetSum _ (fun row _ => integrable_finsetSum _
        (fun column _ => htermIntegrable row column))]
      exact Finset.sum_congr rfl (fun row _ => integral_finsetSum _
        (fun column _ => htermIntegrable row column))
    have hmoved (row column : Fin dimension) :
        (∫ point in region, operator.a point row column * gradient row point * partialD column test point) =
          -(∫ point in region, term row column point * test point) :=
      (hpair row column).integral_mul_partialD_eq (hhessian column row) htest hsupport hsubset
    have hsolve := hsolution test htest hsupport hsubset
    simp only [zero_mul, integral_zero, Finset.sum_const_zero, add_zero] at hsolve
    have hsolveExpanded : -(∑ row, ∑ column, ∫ point in region,
        term row column point * test point) = ∫ point in region, source point * test point := by
      simpa only [hmoved, Finset.sum_neg_distrib] using hsolve
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := region)
      (fun point hpoint => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (hsubset h)), zero_smul])]
    have hreshape : (fun point => test point • residual point) =
        fun point => source point * test point + ∑ row, ∑ column, term row column point * test point := by
      funext point
      simp only [residual, smul_eq_mul, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro row _
        exact Finset.sum_congr rfl (fun column _ => mul_comm _ _)
    rw [hreshape, integral_add hsourceIntegrable hsumIntegrable, hsumIntegral]
    linarith only [hsolveExpanded]
  have hzero := hregion.ae_eq_zero_of_integral_contDiff_smul_eq_zero hresidualLocal htestZero
  exact (ae_restrict_iff' hregion.measurableSet).mpr hzero

end JSPPenrose.BoundaryH3
