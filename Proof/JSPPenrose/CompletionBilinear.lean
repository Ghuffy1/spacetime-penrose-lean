module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
Bounded bilinear forms extend in both variables to the Hilbert completion.
The construction uses the existing continuous-linear extension in each slot.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open UniformSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_fromCompletion_le (functional : E →L[ℝ] ℝ) :
    ‖functional.fromCompletion‖ ≤ ‖functional‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg functional)
  intro value
  refine Completion.induction_on value ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro original
    simpa only [ContinuousLinearMap.fromCompletion_apply_coe, Completion.norm_coe] using
      functional.le_opNorm original

def completionFunctionalMap : (E →L[ℝ] ℝ) →L[ℝ] (Completion E →L[ℝ] ℝ) :=
  LinearMap.mkContinuous {
    toFun := fun functional => functional.fromCompletion
    map_add' := by
      intro first second
      apply ContinuousLinearMap.ext
      intro value
      refine Completion.induction_on value ?_ ?_
      · exact isClosed_eq (by fun_prop) (by fun_prop)
      · intro original
        simp only [ContinuousLinearMap.fromCompletion_apply_coe, ContinuousLinearMap.add_apply]
    map_smul' := by
      intro scalar functional
      apply ContinuousLinearMap.ext
      intro value
      refine Completion.induction_on value ?_ ?_
      · exact isClosed_eq (by fun_prop) (by fun_prop)
      · intro original
        simp only [ContinuousLinearMap.fromCompletion_apply_coe,
          ContinuousLinearMap.smul_apply, RingHom.id_apply]
  } 1 (fun functional => by
    change ‖functional.fromCompletion‖ ≤ 1 * ‖functional‖
    simpa only [one_mul] using norm_fromCompletion_le functional)

def completionBilinear (form : E →L[ℝ] E →L[ℝ] ℝ) :
    Completion E →L[ℝ] Completion E →L[ℝ] ℝ :=
  (completionFunctionalMap.comp form).fromCompletion

theorem completionBilinear_coe (form : E →L[ℝ] E →L[ℝ] ℝ) (first second : E) :
    completionBilinear form (first : Completion E) (second : Completion E) = form first second := by
  simp only [completionBilinear, ContinuousLinearMap.fromCompletion_apply_coe,
    ContinuousLinearMap.comp_apply, completionFunctionalMap, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]

theorem completionBilinear_bound (form : E →L[ℝ] E →L[ℝ] ℝ)
    (bound : ℝ) (hbound : ∀ first second : E,
      |form first second| ≤ bound * ‖first‖ * ‖second‖)
    (first second : Completion E) :
    |completionBilinear form first second| ≤ bound * ‖first‖ * ‖second‖ := by
  refine Completion.induction_on first ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro originalFirst
    refine Completion.induction_on second ?_ ?_
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · intro originalSecond
      simpa only [completionBilinear_coe, Completion.norm_coe] using
        hbound originalFirst originalSecond

end

end JSPPenrose
