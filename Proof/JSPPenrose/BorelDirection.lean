import JSPPenrose.BorelHalf

/-! Full smooth jets agree with half-space normal jets and one-dimensional derivatives on the transverse line. -/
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


lemma jet_sub (hf : ContDiffOn ℝ ∞ f (half A)) (hg : ContDiffOn ℝ ∞ g (half A))
    (n : ℕ) : EqOn (jet A (f - g) n) (jet A f n - jet A g n) (half A) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro x hx
    rw [jet_succ,jet_succ,jet_succ,Pi.sub_apply]
    unfold normal
    rw [fderivWithin_congr' ih hx,fderivWithin_sub (unique A x hx)
      ((jet_smooth A hf n).differentiableOn (by simp) x hx)
      ((jet_smooth A hg n).differentiableOn (by simp) x hx),sub_apply]

lemma full (hf : ContDiff ℝ ∞ f) (n : ℕ) : EqOn (jet A f n)
    (fun y => iteratedFDeriv ℝ n f y (fun _ => A.e)) (half A) := by
  induction n with
  | zero =>
    intro y _
    simp only [jet_zero,iteratedFDeriv_zero_apply]
  | succ n ih =>
    intro y hy
    dsimp only
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) y :=
      hf.differentiable_iteratedFDeriv (m := n)
        (lt_of_lt_of_le (show (n:ℕ∞ω) < ↑(n+1) by exact_mod_cast Nat.lt_succ_self n) (by simp)) y
    have hh := hd.continuousMultilinear_apply_const (fun _ => A.e)
    rw [jet_succ,normal,fderivWithin_congr' ih hy,hh.fderivWithin (unique A y hy),
      hd.iteratedFDeriv_succ_apply_left']
    rfl

lemma along (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : E) :
    iteratedDeriv n (fun t : ℝ => f (x + t • A.e)) 0 =
      iteratedFDeriv ℝ n f x (fun _ => A.e) := by
  let c := (ContinuousLinearMap.id ℝ ℝ).smulRight A.e
  have hg : ContDiff ℝ ∞ (fun z => f (x + z)) := hf.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ n ((fun z => f (x + z)) ∘ c) 0 (fun _ => 1) = _
  rw [c.iteratedFDeriv_comp_right hg _ (by simp),map_zero,iteratedFDeriv_comp_add_left,
    add_zero,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [c,smulRight_apply,id_apply,one_smul]

end Robinson.SmoothFlow.Face.Jets
end JSPPenrose.FixedProfileJet.ExhaustionData
