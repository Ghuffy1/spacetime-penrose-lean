module

public import JSPPenrose.LocalEllipticRestriction

/-! Compactly supported tests restrict the original scalar-source divergence equation. -/

@[expose] public section

namespace JSPPenrose

open Filter Function MeasureTheory Set
open EllipticPdes

theorem weak_flux_equation_restrict
    {dimension : ℕ} {domain region : Set (EuclideanSpace ℝ (Fin dimension))}
    (hsubset : region ⊆ domain)
    (flux : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension))
    (source : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (hequation : ∀ test : testFunctions domain,
      (∫ point in domain, inner ℝ (flux point)
        (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) =
          ∫ point in domain, source point * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) :
    ∀ test : testFunctions region,
      (∫ point in region, inner ℝ (flux point)
        (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) =
          ∫ point in region, source point * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point := by
  intro test
  let outerTest : testFunctions domain :=
    ⟨test, test.property.1, test.property.2.1, test.property.2.2.trans hsubset⟩
  have hfluxZero (point : EuclideanSpace ℝ (Fin dimension)) (hpoint : point ∉ region) :
      inner ℝ (flux point) (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) = 0 := by
    have hderivative := fderiv_of_notMem_tsupport ℝ
      (fun h => hpoint (test.property.2.2 h))
    simp only [gradient, hderivative, map_zero, inner_zero_right]
  have hsourceZero (point : EuclideanSpace ℝ (Fin dimension)) (hpoint : point ∉ region) :
      source point * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point = 0 := by
    have hzero : (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point = 0 := by
      by_contra hnonzero
      exact hpoint (test.property.2.2 (subset_closure (mem_support.mpr hnonzero)))
    rw [hzero, mul_zero]
  calc
    _ = ∫ point in domain, inner ℝ (flux point)
        (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hfluxZero,
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun point hpoint => hfluxZero point (fun h => hpoint (hsubset h)))]
    _ = ∫ point in domain, source point * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point := hequation outerTest
    _ = _ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsourceZero,
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun point hpoint => hsourceZero point (fun h => hpoint (hsubset h)))]

end JSPPenrose
