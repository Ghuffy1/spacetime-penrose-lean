import JSPPenrose.BorelHalf

/-! Vanishing of all normal derivatives on a face passes to the full differential. -/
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


lemma mixed (hf : ContDiffOn ℝ ∞ f (half A)) (hx : x ∈ half A) :
    normal A (fderivWithin ℝ f (half A)) x =
      fderivWithin ℝ (normal A f) (half A) x := by
  have hh := ((derivative_smooth A hf).differentiableOn (by simp) x hx).hasFDerivWithinAt
  have hd := (hh.clm_apply (hasFDerivWithinAt_const A.e x (half A))).fderivWithin (unique A x hx)
  have he := (hf x hx).isSymmSndFDerivWithinAt (by simp) (unique A) (close A hx) hx
  ext v
  unfold normal
  rw [hd,add_apply,comp_apply,zero_apply,map_zero,zero_add,flip_apply]
  exact he A.e v

lemma jet_derivative (hf : ContDiffOn ℝ ∞ f (half A)) (n : ℕ) :
    EqOn (jet A (fderivWithin ℝ f (half A)) n)
      (fderivWithin ℝ (jet A f n) (half A)) (half A) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro x hx
    rw [jet_succ,jet_succ,← mixed A (jet_smooth A hf n) hx]
    unfold normal
    rw [fderivWithin_congr' ih hx]

lemma derivative_zero (hf : ContDiffOn ℝ ∞ f (half A)) (hx : A.t x = 0)
    (hz : ∀ x : E, A.t x = 0 → f x = 0) (hn : normal A f x = 0) :
    fderivWithin ℝ f (half A) x = 0 := by
  have hd := (hf.differentiableOn (by simp) x (on A hx)).hasFDerivWithinAt
  rw [← proj_fix A hx] at hd
  have he := hd.comp_hasFDerivAt x (proj A).hasFDerivAt (Eventually.of_forall (proj_mem A))
  have h := he.fderiv
  have hi : f ∘ proj A = fun _ => 0 := funext fun y => hz _ (proj_zero A y)
  rw [hi,fderiv_fun_const,proj_fix A hx] at h
  ext v
  have hv := congrArg (fun P : E →L[ℝ] F => P v) h
  change 0 = fderivWithin ℝ f (half A) x (proj A v) at hv
  unfold normal at hn
  rw [proj_eq,map_sub,map_smul,hn,smul_zero,sub_zero] at hv
  exact hv.symm

lemma flat_derivative (hf : ContDiffOn ℝ ∞ f (half A)) (h : Flat A f) :
    Flat A (fderivWithin ℝ f (half A)) := by
  intro n x hx
  rw [jet_derivative A hf n (on A hx)]
  apply derivative_zero A (jet_smooth A hf n) hx (h n)
  rw [← jet_succ]
  exact h _ _ hx

end Robinson.SmoothFlow.Face.Jets
end JSPPenrose.FixedProfileJet.ExhaustionData
