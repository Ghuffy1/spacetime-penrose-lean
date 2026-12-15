module

public import EllipticPdes.Regularity.Interior.EnergyBound
public import EllipticPdes.Regularity.Local.WeakSolution

/-!
Discrete integration by parts for an arbitrary L2 flux, using the
existing admissible Evans test. The calculation is independent of a
linear coefficient representation and applies to a nonlinear flux
evaluated at an H1 weak gradient.

The support and cutoff arguments reuse the constructions of
EllipticPdes.Regularity.Interior.EnergyBound by Alejandro Soto Franco.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

variable {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
  {cutoff outerCutoff : EuclideanSpace ℝ (Fin dimension) → ℝ}

theorem weak_form_of_test_functions (flux : Fin dimension → L2D region) (forcing : L2D region)
    (hweak : ∀ test : EuclideanSpace ℝ (Fin dimension) → ℝ, ∀ htest : IsTestFn region test,
      (∑ derivative, inner ℝ (flux derivative) (htest.testGraph derivative.succ)) =
        inner ℝ forcing (htest.testGraph 0)) :
    ∀ test : H01 region,
      (∑ derivative, inner ℝ (flux derivative) ((test : H1amb region) derivative.succ)) =
        inner ℝ forcing ((test : H1amb region) 0) := by
  let fluxFunctional : H1amb region →L[ℝ] ℝ := ∑ derivative,
    (innerSL ℝ (flux derivative)).comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (dimension + 1) => L2D region) derivative.succ)
  let forcingFunctional : H1amb region →L[ℝ] ℝ :=
    (innerSL ℝ forcing).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (dimension + 1) => L2D region) 0)
  have hclosed : IsClosed {test | fluxFunctional test = forcingFunctional test} :=
    isClosed_eq fluxFunctional.continuous forcingFunctional.continuous
  have hsubset : (H01 region : Set (H1amb region)) ⊆ {test | fluxFunctional test = forcingFunctional test} := by
    apply H01_subset_of_isClosed hclosed
    intro test htest
    simpa only [Set.mem_ofPred_eq, fluxFunctional, forcingFunctional, _root_.sum_apply,
      ContinuousLinearMap.comp_apply, PiLp.proj_apply, innerSL_apply_apply] using hweak test htest
  intro test
  have h := hsubset test.property
  simpa only [Set.mem_setOf_eq, fluxFunctional, forcingFunctional, _root_.sum_apply,
    ContinuousLinearMap.comp_apply, PiLp.proj_apply, innerSL_apply_apply] using h

private theorem diffQuot_zero_off_support (hregion : MeasurableSet region)
    (direction : Fin dimension) (step : ℝ) (function : L2D region)
    (support : Set (EuclideanSpace ℝ (Fin dimension)))
    (hsupport : ∀ᵐ point ∂volume,
      (extendL2 hregion function) point ≠ 0 → point ∈ support) :
    ∀ᵐ point ∂volume.restrict region, point ∉ support → point + hshift direction step ∉ support →
      diffQuotD direction step hregion function point = 0 := by
  have hshifted := ae_comp_add_right (hshift direction step) hsupport
  filter_upwards [coeFn_diffQuotD direction step hregion function,
    ae_restrict_of_ae hsupport, ae_restrict_of_ae hshifted,
    ae_restrict_of_ae (coeFn_extendL2 hregion function), ae_restrict_mem hregion]
    with point hdifference hsupportPoint hsupportShifted hextend hpoint hnot hshiftNot
  have hfirst : extendL2 hregion function (point + hshift direction step) = 0 := by
    by_contra hnonzero
    exact hshiftNot (hsupportShifted hnonzero)
  have hlast : function point = 0 := by
    by_contra hnonzero
    apply hnot
    apply hsupportPoint
    rw [hextend, indicator_of_mem hpoint]
    exact hnonzero
  rw [hdifference, hfirst, hlast, sub_zero, zero_div]

private theorem outer_cutoff_invisible (hregion : MeasurableSet region)
    (houter : IsTestFn region outerCutoff) (direction : Fin dimension) (step : ℝ)
    (function : L2D region) (support : Set (EuclideanSpace ℝ (Fin dimension)))
    (hsupport : ∀ᵐ point ∂volume,
      (extendL2 hregion function) point ≠ 0 → point ∈ support)
    (hone : ∀ point ∈ region, point ∈ support ∨ point + hshift direction step ∈ support →
      outerCutoff point = 1) :
    mulTest houter (diffQuotD direction step hregion function) =
      diffQuotD direction step hregion function := by
  apply Lp.ext
  filter_upwards [mulCutoff_coeFn houter (diffQuotD direction step hregion function),
    diffQuot_zero_off_support hregion direction step function support hsupport,
    ae_restrict_mem hregion] with point hcutoff hzero hpoint
  rw [hcutoff]
  by_cases hnonzero : diffQuotD direction step hregion function point = 0
  · rw [hnonzero, mul_zero]
  · have hmember : point ∈ support ∨ point + hshift direction step ∈ support := by
      by_contra houtside
      exact hnonzero (hzero (not_or.mp houtside).1 (not_or.mp houtside).2)
    rw [hone point hpoint hmember, one_mul]

private theorem outer_derivative_invisible (hregion : MeasurableSet region)
    (houter : IsTestFn region outerCutoff) (derivative direction : Fin dimension) (step : ℝ)
    (function : L2D region) (support : Set (EuclideanSpace ℝ (Fin dimension)))
    (hsupport : ∀ᵐ point ∂volume,
      (extendL2 hregion function) point ≠ 0 → point ∈ support)
    (hzero : ∀ point ∈ region, point ∈ support ∨ point + hshift direction step ∈ support →
      partialD derivative outerCutoff point = 0) :
    mulTestPartial houter derivative (diffQuotD direction step hregion function) = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [mulCutoffPartial_coeFn houter derivative (diffQuotD direction step hregion function),
    diffQuot_zero_off_support hregion direction step function support hsupport,
    ae_restrict_mem hregion] with point hcutoff hvanish hpoint
  rw [hcutoff]
  by_cases hnonzero : diffQuotD direction step hregion function point = 0
  · simp only [hnonzero, mul_zero, Pi.zero_apply]
  · have hmember : point ∈ support ∨ point + hshift direction step ∈ support := by
      by_contra houtside
      exact hnonzero (hvanish (not_or.mp houtside).1 (not_or.mp houtside).2)
    simp only [hzero point hpoint hmember, zero_mul, Pi.zero_apply]

private theorem inner_block_support (hcutoff : IsTestFn region cutoff) (hregion : MeasurableSet region)
    (direction : Fin dimension) (step : ℝ) (function : H1amb region) (index : Fin (dimension + 1)) :
    ∀ᵐ point ∂volume,
      extendL2 hregion ((cutoffMul (isTestFn_mul hcutoff hcutoff)
        (diffQuotG direction step hregion function)) index) point ≠ 0 →
          point ∈ tsupport (fun other => cutoff other * cutoff other) := by
  apply extendL2_supp_of_ae_restrict
  refine Fin.cases ?_ (fun derivative => ?_) index
  · rw [cutoffMulOn_apply_zero, diffQuotG_apply]
    exact mulTest_ae_eq_zero_off_tsupport (isTestFn_mul hcutoff hcutoff) _
  · rw [cutoffMulOn_apply_succ, diffQuotG_apply, diffQuotG_apply]
    filter_upwards [Lp.coeFn_add
      (mulTest (isTestFn_mul hcutoff hcutoff) (diffQuotD direction step hregion (function derivative.succ)))
      (mulTestPartial (isTestFn_mul hcutoff hcutoff) derivative (diffQuotD direction step hregion (function 0))),
      mulCutoff_coeFn (isTestFn_mul hcutoff hcutoff) (diffQuotD direction step hregion (function derivative.succ)),
      mulCutoffPartial_coeFn (isTestFn_mul hcutoff hcutoff) derivative
        (diffQuotD direction step hregion (function 0))]
      with point hadd hproduct hderivative hpoint
    have hvalue : cutoff point * cutoff point = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun other => cutoff other * cutoff other) hpoint
    have hpartial : partialD derivative (fun other => cutoff other * cutoff other) point = 0 :=
      image_eq_zero_of_notMem_tsupport
        (f := partialD derivative (fun other => cutoff other * cutoff other))
        (fun h => hpoint (tsupport_partialD_subset derivative _ h))
    rw [hadd, Pi.add_apply, hproduct, hderivative, hvalue, hpartial, zero_mul, zero_mul, add_zero]

theorem evans_test_coordinate (hregion : MeasurableSet region)
    (hcutoff : IsTestFn region cutoff) (houter : IsTestFn region outerCutoff)
    {direction : Fin dimension} {step : ℝ}
    (hadmissible : ShiftAdmissible region cutoff outerCutoff direction step)
    (function : H01 region) (index : Fin (dimension + 1)) :
    (evansTest hregion hcutoff houter hadmissible function : H1amb region) index =
      -diffQuotD direction (-step) hregion
        ((cutoffMul (isTestFn_mul hcutoff hcutoff)
          (diffQuotG direction step hregion (function : H1amb region))) index) := by
  let block := cutoffMul (isTestFn_mul hcutoff hcutoff)
    (diffQuotG direction step hregion (function : H1amb region))
  have hsupport (index : Fin (dimension + 1)) :=
    inner_block_support hcutoff hregion direction step (function : H1amb region) index
  have hcoordinate : (evansTest hregion hcutoff houter hadmissible function : H1amb region) index =
      -(cutoffMul houter (diffQuotG direction (-step) hregion block)) index := by
    rfl
  rw [hcoordinate]
  refine Fin.cases ?_ (fun derivative => ?_) index
  · rw [cutoffMulOn_apply_zero, diffQuotG_apply,
      outer_cutoff_invisible hregion houter direction (-step) (block 0) _ (hsupport 0) hadmissible.theta_one]
  · rw [cutoffMulOn_apply_succ, diffQuotG_apply, diffQuotG_apply,
      outer_cutoff_invisible hregion houter direction (-step) (block derivative.succ) _
        (hsupport derivative.succ) hadmissible.theta_one,
      outer_derivative_invisible hregion houter derivative direction (-step) (block 0) _
        (hsupport 0) (hadmissible.dtheta_zero derivative), add_zero]

theorem supported_difference_pairing (hregion : MeasurableSet region) (direction : Fin dimension)
    (step : ℝ) (flux test : L2D region)
    (hsupport : ∀ᵐ point ∂volume,
      extendL2 hregion test (point + hshift direction (-step)) ≠ 0 → point ∈ region) :
    inner ℝ flux (-diffQuotD direction (-step) hregion test) =
      inner ℝ (diffQuotD direction step hregion flux) test := by
  rw [inner_neg_right, ← (extendL2 hregion).inner_map_map,
    extendL2_diffQuotD_eq direction (-step) hregion test hsupport,
    ← diffQuot_inner_adjoint direction step (extendL2 hregion flux) (extendL2 hregion test),
    real_inner_comm (extendL2 hregion test) _,
    extendL2_inner_restrictL2, restrictL2_diffQuot_extendL2, real_inner_comm test]

theorem evans_flux_identity (hregion : MeasurableSet region)
    (hcutoff : IsTestFn region cutoff) (houter : IsTestFn region outerCutoff)
    {direction : Fin dimension} {step : ℝ}
    (hadmissible : ShiftAdmissible region cutoff outerCutoff direction step)
    (function : H01 region) (flux : Fin dimension → L2D region) :
    (∑ derivative, inner ℝ (flux derivative)
      ((evansTest hregion hcutoff houter hadmissible function : H1amb region) derivative.succ)) =
      ∑ derivative, inner ℝ (diffQuotD direction step hregion (flux derivative))
        ((cutoffMul (isTestFn_mul hcutoff hcutoff)
          (diffQuotG direction step hregion (function : H1amb region))) derivative.succ) := by
  apply Finset.sum_congr rfl
  intro derivative _
  rw [evans_test_coordinate hregion hcutoff houter hadmissible function derivative.succ]
  apply supported_difference_pairing
  filter_upwards [ae_comp_add_right (hshift direction (-step))
    (inner_block_support hcutoff hregion direction step (function : H1amb region) derivative.succ)]
    with point hsupport hnonzero
  have hmember := hadmissible.shift_in _ (hsupport hnonzero)
  have hequal : point + hshift direction (-step) + hshift direction step = point := by
    rw [hshift_neg]
    abel
  rwa [hequal] at hmember

theorem evans_weak_identity (hregion : MeasurableSet region)
    (hcutoff : IsTestFn region cutoff) (houter : IsTestFn region outerCutoff)
    {direction : Fin dimension} {step : ℝ}
    (hadmissible : ShiftAdmissible region cutoff outerCutoff direction step)
    (function : H01 region) (flux : Fin dimension → L2D region) (forcing : L2D region)
    (hweak : ∀ test : H01 region,
      (∑ derivative, inner ℝ (flux derivative) ((test : H1amb region) derivative.succ)) =
        inner ℝ forcing ((test : H1amb region) 0)) :
    (∑ derivative, inner ℝ (diffQuotD direction step hregion (flux derivative))
      ((cutoffMul (isTestFn_mul hcutoff hcutoff)
        (diffQuotG direction step hregion (function : H1amb region))) derivative.succ)) =
      inner ℝ forcing ((evansTest hregion hcutoff houter hadmissible function : H1amb region) 0) := by
  rw [← evans_flux_identity hregion hcutoff houter hadmissible function flux]
  exact hweak _

end

end JSPPenrose.NonlinearEvans
