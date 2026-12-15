module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Topology.Piecewise
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! A C1 function on a closed half-space has an actual C1 extension. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open ContinuousLinearMap Filter Set
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def halfSpaceNormalScale (factor : ℝ) : (ℝ × E) →L[ℝ] ℝ × E :=
  ((-factor) • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)

private theorem normalScale_apply (factor : ℝ) (point : ℝ × E) :
    halfSpaceNormalScale factor point = (-factor * point.1, point.2) := rfl

private theorem normalScale_zero (factor : ℝ) (point : ℝ × E) (hpoint : point.1 = 0) :
    halfSpaceNormalScale factor point = point := by
  rw [normalScale_apply]
  exact Prod.ext (by simp [hpoint]) rfl

private theorem normalScale_combination :
    (3 : ℝ) • halfSpaceNormalScale (E := E) 1 -
      (2 : ℝ) • halfSpaceNormalScale 2 = ContinuousLinearMap.id ℝ (ℝ × E) := by
  apply ContinuousLinearMap.ext
  intro point
  apply Prod.ext
  · change 3 * (-(1 : ℝ) * point.1) - 2 * (-(2 : ℝ) * point.1) = point.1
    ring
  · change (3 : ℝ) • point.2 - (2 : ℝ) • point.2 = point.2
    rw [← sub_smul]
    norm_num

def halfSpaceC1Extension (function : ℝ × E → F) (point : ℝ × E) : F :=
  if 0 ≤ point.1 then function point
  else (3 : ℝ) • function (halfSpaceNormalScale 1 point) -
    (2 : ℝ) • function (halfSpaceNormalScale 2 point)

private def extensionDerivative (derivative : ℝ × E → (ℝ × E) →L[ℝ] F)
    (point : ℝ × E) : (ℝ × E) →L[ℝ] F :=
  if 0 ≤ point.1 then derivative point
  else (3 : ℝ) • (derivative (halfSpaceNormalScale 1 point)).comp (halfSpaceNormalScale 1) -
    (2 : ℝ) • (derivative (halfSpaceNormalScale 2 point)).comp (halfSpaceNormalScale 2)

private theorem derivativeCombination (derivative : (ℝ × E) →L[ℝ] F) :
    (3 : ℝ) • derivative.comp (halfSpaceNormalScale 1) -
      (2 : ℝ) • derivative.comp (halfSpaceNormalScale 2) = derivative := by
  calc
    _ = derivative.comp ((3 : ℝ) • halfSpaceNormalScale 1 -
        (2 : ℝ) • halfSpaceNormalScale 2) := by
      apply ContinuousLinearMap.ext
      intro vector
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, map_sub, map_smul]
    _ = derivative := by rw [normalScale_combination, ContinuousLinearMap.comp_id]

theorem halfSpaceC1Extension_contDiff
    {function : ℝ × E → F}
    (hfunction : ContDiffOn ℝ 1 function {point : ℝ × E | 0 ≤ point.1}) :
    ContDiff ℝ 1 (halfSpaceC1Extension function) ∧
      EqOn (halfSpaceC1Extension function) function {point : ℝ × E | 0 ≤ point.1} ∧
      ∀ point, 0 ≤ point.1 → fderiv ℝ (halfSpaceC1Extension function) point =
        fderivWithin ℝ function {other : ℝ × E | 0 ≤ other.1} point := by
  let upper : Set (ℝ × E) := {point | 0 ≤ point.1}
  let lower : Set (ℝ × E) := {point | point.1 ≤ 0}
  let derivative := fderivWithin ℝ function upper
  let reflected := fun point : ℝ × E =>
    (3 : ℝ) • function (halfSpaceNormalScale 1 point) -
      (2 : ℝ) • function (halfSpaceNormalScale 2 point)
  let lowerDerivative := fun point : ℝ × E =>
    (3 : ℝ) • (derivative (halfSpaceNormalScale 1 point)).comp (halfSpaceNormalScale 1) -
      (2 : ℝ) • (derivative (halfSpaceNormalScale 2 point)).comp (halfSpaceNormalScale 2)
  have hupperClosed : IsClosed upper := isClosed_le continuous_const continuous_fst
  have hlowerClosed : IsClosed lower := isClosed_le continuous_fst continuous_const
  have hunion : upper ∪ lower = univ := by
    ext point
    simp only [upper, lower, mem_union, mem_setOf_eq, mem_univ, iff_true]
    exact le_total 0 point.1
  have hunique : UniqueDiffOn ℝ upper := by
    apply uniqueDiffOn_convex
      ((convex_Ici (0 : ℝ)).linear_preimage (ContinuousLinearMap.fst ℝ ℝ E).toLinearMap)
    refine ⟨(1, 0), mem_interior_iff_mem_nhds.mpr ?_⟩
    exact mem_of_superset
      ((isOpen_lt continuous_const continuous_fst).mem_nhds (by norm_num : (0 : ℝ) < (1 : ℝ)))
      (fun _ h => h.le)
  have hmaps (factor : ℝ) (hfactor : 0 ≤ factor) :
      MapsTo (halfSpaceNormalScale factor) lower upper := by
    intro point hpoint
    change 0 ≤ (halfSpaceNormalScale factor point).1
    rw [normalScale_apply]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hfactor) hpoint
  have hequalUpper : EqOn (halfSpaceC1Extension function) function upper := by
    intro point hpoint
    exact if_pos hpoint
  have hequalLower : EqOn (halfSpaceC1Extension function) reflected lower := by
    intro point hpoint
    by_cases hnonnegative : 0 ≤ point.1
    · have hzero : point.1 = 0 := le_antisymm hpoint hnonnegative
      simp only [halfSpaceC1Extension, if_pos hnonnegative, reflected,
        normalScale_zero _ _ hzero, ← sub_smul]
      norm_num
    · exact if_neg hnonnegative
  have hderivativeBoundary (point : ℝ × E) (hpoint : point.1 = 0) :
      lowerDerivative point = derivative point := by
    dsimp only [lowerDerivative]
    rw [normalScale_zero _ _ hpoint, normalScale_zero _ _ hpoint]
    exact derivativeCombination _
  have hderivativeLowerEq : EqOn (extensionDerivative derivative) lowerDerivative lower := by
    intro point hpoint
    by_cases hnonnegative : 0 ≤ point.1
    · simpa only [extensionDerivative, if_pos hnonnegative] using
        (hderivativeBoundary point (le_antisymm hpoint hnonnegative)).symm
    · exact if_neg hnonnegative
  have hderivativeContinuous : ContinuousOn derivative upper :=
    hfunction.continuousOn_fderivWithin hunique le_rfl
  have hupperContinuous : ContinuousOn (extensionDerivative derivative) upper := by
    apply hderivativeContinuous.congr
    intro point hpoint
    exact if_pos hpoint
  have hlowerContinuous : ContinuousOn (extensionDerivative derivative) lower := by
    have hfirst : ContinuousOn (fun point =>
        (derivative (halfSpaceNormalScale 1 point)).comp (halfSpaceNormalScale 1)) lower :=
      (hderivativeContinuous.comp (halfSpaceNormalScale (E := E) 1).continuous.continuousOn
        (hmaps 1 (by norm_num))).clm_comp continuousOn_const
    have hsecond : ContinuousOn (fun point =>
        (derivative (halfSpaceNormalScale 2 point)).comp (halfSpaceNormalScale 2)) lower :=
      (hderivativeContinuous.comp (halfSpaceNormalScale (E := E) 2).continuous.continuousOn
        (hmaps 2 (by norm_num))).clm_comp continuousOn_const
    exact ((hfirst.const_smul (3 : ℝ)).sub (hsecond.const_smul (2 : ℝ))).congr hderivativeLowerEq
  have hcontinuous : Continuous (extensionDerivative derivative) := by
    rw [← continuousOn_univ, ← hunion]
    exact hupperContinuous.union_of_isClosed hlowerContinuous hupperClosed hlowerClosed
  have hupperDerivative (point : ℝ × E) (hpoint : point ∈ upper) :
      HasFDerivWithinAt (halfSpaceC1Extension function) (derivative point) upper point :=
    (hfunction.differentiableOn one_ne_zero point hpoint).hasFDerivWithinAt.congr' hequalUpper hpoint
  have hlowerDerivative (point : ℝ × E) (hpoint : point ∈ lower) :
      HasFDerivWithinAt (halfSpaceC1Extension function) (lowerDerivative point) lower point := by
    have hfirst := ((hfunction.differentiableOn one_ne_zero _ (hmaps 1 (by norm_num) hpoint)).hasFDerivWithinAt).comp
      point (halfSpaceNormalScale (E := E) 1).hasFDerivAt.hasFDerivWithinAt (hmaps 1 (by norm_num))
    have hsecond := ((hfunction.differentiableOn one_ne_zero _ (hmaps 2 (by norm_num) hpoint)).hasFDerivWithinAt).comp
      point (halfSpaceNormalScale (E := E) 2).hasFDerivAt.hasFDerivWithinAt (hmaps 2 (by norm_num))
    exact ((hfirst.const_smul (3 : ℝ)).sub (hsecond.const_smul (2 : ℝ))).congr' hequalLower hpoint
  have hderivative (point : ℝ × E) :
      HasFDerivAt (halfSpaceC1Extension function) (extensionDerivative derivative point) point := by
    by_cases hnonnegative : 0 ≤ point.1
    · have hupper := hupperDerivative point hnonnegative
      have hlower : HasFDerivWithinAt (halfSpaceC1Extension function) (derivative point) lower point := by
        by_cases hnonpositive : point.1 ≤ 0
        · simpa only [hderivativeBoundary point (le_antisymm hnonpositive hnonnegative)] using
            hlowerDerivative point hnonpositive
        · apply HasFDerivWithinAt.of_notMem_closure
          rw [hlowerClosed.closure_eq]
          exact hnonpositive
      have h := hupper.union hlower
      rw [hunion] at h
      simpa only [extensionDerivative, if_pos hnonnegative] using h.hasFDerivAt (by simp)
    · have hnonpositive : point.1 ≤ 0 := (lt_of_not_ge hnonnegative).le
      have hupper : HasFDerivWithinAt (halfSpaceC1Extension function) (lowerDerivative point) upper point := by
        apply HasFDerivWithinAt.of_notMem_closure
        rw [hupperClosed.closure_eq]
        exact hnonnegative
      have h := hupper.union (hlowerDerivative point hnonpositive)
      rw [hunion] at h
      simpa only [extensionDerivative, if_neg hnonnegative, lowerDerivative] using h.hasFDerivAt (by simp)
  refine ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨_, hcontinuous, hderivative⟩, hequalUpper, ?_⟩
  intro point hpoint
  simpa only [extensionDerivative, if_pos hpoint] using (hderivative point).fderiv

end

end JSPPenrose
