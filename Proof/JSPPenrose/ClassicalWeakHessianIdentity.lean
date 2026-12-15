module

public import JSPPenrose.WeakCompactHessian
public import JSPPenrose.ScalarInteriorH2

/-! A genuine weak Hessian of a C2 representative agrees with its classical second derivatives. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff
open EllipticPdes EllipticPdes.Sobolev EllipticPdes.Embedding

theorem classical_first_partials_of_weak_frechet
    {region : Set SpatialPoint} (hregion : IsOpen region) (function : SpatialPoint → ℝ)
    (hfunction : ContDiffOn ℝ 1 function region)
    (first : SpatialIndex → SpatialPoint → ℝ)
    (hweak : HasWeakFDerivOn ⟨region, hregion⟩ function (gradCLM first) volume) :
    ∀ direction, first direction =ᵐ[volume.restrict region] partialD direction function := by
  have hequal := hweak.ae_eq (hasWeakFDerivOn_fderiv hfunction)
  intro direction
  filter_upwards [hequal] with point hpoint
  have hevaluation := congrArg
    (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (EuclideanSpace.single direction 1)) hpoint
  simpa only [gradCLM_apply_single, partialD] using hevaluation

theorem classical_second_partials_of_weak_frechet
    {region : Set SpatialPoint} (hregion : IsOpen region) (function : SpatialPoint → ℝ)
    (hfunction : ContDiffOn ℝ 2 function region)
    (first : SpatialIndex → SpatialPoint → ℝ)
    (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hfirst : HasWeakFDerivOn ⟨region, hregion⟩ function (gradCLM first) volume)
    (hsecond : ∀ row, HasWeakFDerivOn ⟨region, hregion⟩
      (first row) (gradCLM (second row)) volume) :
    ∀ row column, second row column =ᵐ[volume.restrict region]
      partialD column (partialD row function) := by
  have hfirstEqual := classical_first_partials_of_weak_frechet hregion function
    (hfunction.of_le (by norm_num)) first hfirst
  intro row
  have hpartial : ContDiffOn ℝ 1 (partialD row function) region :=
    (hfunction.fderiv_of_isOpen hregion (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply contDiffOn_const
  exact classical_first_partials_of_weak_frechet hregion (partialD row function)
    hpartial (second row) ((hsecond row).congr_ae (hfirstEqual row) EventuallyEq.rfl)

theorem weakHessianSquare_integrable {measure : Measure SpatialPoint}
    (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hsecond : ∀ row column, MemLp (second row column) 2 measure) :
    Integrable (weakHessianSquare second) measure := by
  change Integrable (fun point => ∑ row : SpatialIndex, ∑ column : SpatialIndex,
    second row column point ^ 2) measure
  exact integrable_finsetSum _ fun row _ =>
    integrable_finsetSum _ fun column _ => (hsecond row column).integrable_sq

theorem classical_second_partials_of_weak_hessian
    {region : Set SpatialPoint} (hregion : IsOpen region) (function : SpatialPoint → ℝ)
    (hfunction : ContDiffOn ℝ 2 function region)
    (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hweak : ∀ row, HasWeakGradOn region (partialD row function) (second row))
    (hsecond : ∀ row column, MemLp (second row column) 2 (volume.restrict region)) :
    ∀ row column, second row column =ᵐ[volume.restrict region]
      partialD column (partialD row function) := by
  have hfirst (row : SpatialIndex) : ContDiffOn ℝ 1 (partialD row function) region :=
    (hfunction.fderiv_of_isOpen hregion (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply contDiffOn_const
  intro row column
  have hclassical := hasWeakGradOn_of_coordinate_contDiffOn hregion (hfirst row)
  have hintegrable : LocallyIntegrableOn (second row column) region volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hsecond row column).locallyIntegrable (by norm_num))
  have hcontinuous : ContinuousOn (partialD column (partialD row function)) region :=
    ((hfirst row).continuousOn_fderiv_of_isOpen hregion le_rfl).clm_apply continuousOn_const
  exact HasWeakDerivAlong.ae_eq hregion hintegrable
    (hcontinuous.locallyIntegrableOn hregion.measurableSet)
    ((hasWeakGradOn_iff.mp (hweak row)) column)
    ((hasWeakGradOn_iff.mp hclassical) column)

theorem hessianSquare_ae_eq_weakHessianSquare
    {region : Set SpatialPoint} (hregion : IsOpen region) (function : SpatialPoint → ℝ)
    (hfunction : ContDiffOn ℝ 2 function region)
    (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hweak : ∀ row, HasWeakGradOn region (partialD row function) (second row))
    (hsecond : ∀ row column, MemLp (second row column) 2 (volume.restrict region)) :
    hessianSquare function =ᵐ[volume.restrict region] weakHessianSquare second := by
  have hentries := classical_second_partials_of_weak_hessian hregion function hfunction second hweak hsecond
  filter_upwards [ae_all_iff.mpr (fun row => ae_all_iff.mpr (hentries row))] with point hentry
  change (∑ row : SpatialIndex, ∑ column : SpatialIndex,
    (partialD row (partialD column function) point) ^ 2) =
      ∑ row : SpatialIndex, ∑ column : SpatialIndex, second row column point ^ 2
  calc
    _ = ∑ column : SpatialIndex, ∑ row : SpatialIndex,
        (partialD row (partialD column function) point) ^ 2 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro column _
      apply Finset.sum_congr rfl
      intro row _
      rw [hentry column row]

theorem hessianSquare_ae_eq_weakHessianSquare_of_frechet
    {region : Set SpatialPoint} (hregion : IsOpen region) (function : SpatialPoint → ℝ)
    (hfunction : ContDiffOn ℝ 2 function region)
    (first : SpatialIndex → SpatialPoint → ℝ)
    (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hfirst : HasWeakFDerivOn ⟨region, hregion⟩ function (gradCLM first) volume)
    (hsecond : ∀ row, HasWeakFDerivOn ⟨region, hregion⟩
      (first row) (gradCLM (second row)) volume) :
    hessianSquare function =ᵐ[volume.restrict region] weakHessianSquare second := by
  have hentries := classical_second_partials_of_weak_frechet hregion function
    hfunction first second hfirst hsecond
  filter_upwards [ae_all_iff.mpr (fun row => ae_all_iff.mpr (hentries row))] with point hentry
  change (∑ row : SpatialIndex, ∑ column : SpatialIndex,
    (partialD row (partialD column function) point) ^ 2) =
      ∑ row : SpatialIndex, ∑ column : SpatialIndex, second row column point ^ 2
  calc
    _ = ∑ column : SpatialIndex, ∑ row : SpatialIndex,
        (partialD row (partialD column function) point) ^ 2 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro column _
      apply Finset.sum_congr rfl
      intro row _
      rw [hentry column row]

end

end JSPPenrose.CompactFlatHessian
