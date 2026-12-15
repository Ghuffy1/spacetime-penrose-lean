module

public import JSPPenrose.ScalarH4C2

/-!
A continuous realization of the actual weak Hessian of a C1 scalar
identifies all classical first-derivative rows and gives C2 regularity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open MeasureTheory Set
open scoped ContDiff
open EllipticPdes.Sobolev EllipticPdes.Embedding

theorem contDiffOn_two_of_continuous_weak_hessian
    {region : Set SpatialPoint} (hregion : IsOpen region)
    (function : SpatialPoint → ℝ) (hfunction : ContDiffOn ℝ 1 function region)
    (hessian : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hfirst : ∀ row, IntegrableOn (partialD row function) region volume)
    (hsecond : ∀ row column, IntegrableOn (hessian row column) region volume)
    (hcontinuous : ∀ row column, ContinuousOn (hessian row column) region)
    (hweak : ∀ row, HasWeakGradOn region (partialD row function) (hessian row)) :
    ContDiffOn ℝ 2 function region := by
  have hpartialContinuous (row : SpatialIndex) :
      ContinuousOn (partialD row function) region :=
    (hfunction.continuousOn_fderiv_of_isOpen hregion le_rfl).clm_apply continuousOn_const
  have hpartialDerivative (row : SpatialIndex) {point : SpatialPoint}
      (hpoint : point ∈ region) :
      HasFDerivAt (partialD row function) (gradCLM (hessian row) point) point :=
    hasFDerivAt_of_continuous_weak_gradient hregion (partialD row function)
      (hessian row) (hfirst row) (hsecond row) (hpartialContinuous row)
      (hcontinuous row) (hweak row) hpoint
  have hpartialC1 (row : SpatialIndex) : ContDiffOn ℝ 1 (partialD row function) region := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hregion]
    refine ⟨fun point hpoint => (hpartialDerivative row hpoint).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr ?_⟩
    apply (continuousOn_gradCLM (hcontinuous row)).congr
    intro point hpoint
    exact (hpartialDerivative row hpoint).fderiv
  have hderivative (point : SpatialPoint) :
      fderiv ℝ function point = gradCLM (fun row => partialD row function) point := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
    intro row
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    change fderiv ℝ function point (EuclideanSpace.single row 1) =
      gradCLM (fun row => partialD row function) point (EuclideanSpace.single row 1)
    simpa only [gradCLM_apply_single, partialD]
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hregion]
  refine ⟨hfunction.differentiableOn (by norm_num), by simp, ?_⟩
  apply (contDiffOn_gradCLM hpartialC1).congr
  intro point _
  exact hderivative point

end

end JSPPenrose
