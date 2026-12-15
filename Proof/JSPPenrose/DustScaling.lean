import JSPPenrose.VariationOnCut

/-! Rescaling the compact metric variation to unit coefficient. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Separation
variable {ι : Type*} {f g : ι → ℝ} {r : ℝ}


variable {A S T : Type*}
variable {U : Submodule ℝ (A ⊕ S ⊕ T → ℝ)}

variable [TopologicalSpace T] {t : T} {c s q : ℝ} {a : A → ℝ} {b : S → ℝ}
  {N : Multipliers U}


lemma OnCut.unscale (h : OnCut U c t ((2:ℝ) • a) 0 0 0) : OnCut U c t a 0 0 0 := by
  obtain ⟨v,hv,e,k⟩ := h
  refine ⟨(2:ℝ)⁻¹ • v,hv.const_smul _,?_,bdd_scale (by norm_num : (2:ℝ) ≠ 0) k.bounds,
    k.face,k.objective.smul _,?_⟩
  · rw [Pi.smul_apply,e,smul_zero]
  have hz := U.smul_mem (2:ℝ)⁻¹ k.test
  refine Eq.mp (congrArg (fun a => a ∈ U) ?_) hz
  funext z
  rcases z with i | i | i <;> simp only [join,Sum.elim_inl,Sum.elim_inr,Pi.smul_apply,
    smul_eq_mul,Pi.neg_apply,Pi.zero_apply] <;> ring

end Robinson.Separation

end JSPPenrose.FixedProfileJet.ExhaustionData
