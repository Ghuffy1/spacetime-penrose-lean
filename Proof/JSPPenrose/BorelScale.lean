import JSPPenrose.BorelHalf

/-! Normal dilation and bounds on every Fréchet derivative of a rescaled summand. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow.Face.Jets
open ContinuousLinearMap

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (A : Face E) {f g : E → F} {x : E}


def stretch (r : ℝ) : E →L[ℝ] E := proj A + r • A.t.smulRight A.e

def cost := 1 + ‖proj A‖ + ‖A.t.smulRight A.e‖

def rescale (n : ℕ) (r : ℝ) (f : E → F) := (r ^ n)⁻¹ • (f ∘ stretch A r)

lemma cost_one : 1 ≤ cost A := by
  unfold cost
  linarith only [norm_nonneg (proj A),norm_nonneg (A.t.smulRight A.e)]

lemma stretch_bound {r : ℝ} (hr : 1 ≤ r) : ‖stretch A r‖ ≤ cost A * r := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans hr)]
  unfold cost
  nlinarith only [hr,norm_nonneg (proj A)]

lemma stretch_line (hx : A.t x = 0) (r t : ℝ) :
    stretch A r (x + t • A.e) = x + (r*t) • A.e := by
  rw [stretch,add_apply,proj_eq,smul_apply,smulRight_apply,map_add,map_smul,A.unit,hx,
    smul_eq_mul,mul_one,zero_add,add_sub_cancel_right,mul_smul]

lemma rescale_reg (hf : ContDiff ℝ ∞ f) (n : ℕ) (r : ℝ) :
    ContDiff ℝ ∞ (rescale A n r f) :=
  (hf.comp (stretch A r).contDiff).const_smul _

lemma scale_estimate (hf : ContDiff ℝ ∞ f) (n k : ℕ) {r C : ℝ} (hr : 1 ≤ r)
    (hc : 0 ≤ C) (hb : ∀ y, ‖iteratedFDeriv ℝ k f y‖ ≤ C) (x : E) :
    ‖iteratedFDeriv ℝ k (rescale A n r f) x‖ ≤ (r ^ n)⁻¹ * (C * (cost A * r)^k) := by
  have hp := zero_lt_one.trans_le hr
  have hs := hf.comp (stretch A r).contDiff
  rw [rescale,iteratedFDeriv_const_smul_apply (hs.contDiffAt.of_le (by simp)),
    norm_smul,Real.norm_of_nonneg (by positivity),
    (stretch A r).iteratedFDeriv_comp_right hf x (by simp)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul (hb _) (pow_le_pow_left₀ (norm_nonneg _) (stretch_bound A hr) _)
    (by positivity) hc

end Robinson.SmoothFlow.Face.Jets
end JSPPenrose.FixedProfileJet.ExhaustionData
