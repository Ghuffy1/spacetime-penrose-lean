import JSPPenrose.StaticNoNull

/-! Smooth pointwise composition on the Banach space of continuous paths. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow
set_option synthInstance.maxHeartbeats 250000

open ContinuousLinearMap
variable {D : Type} [TopologicalSpace D] [CompactSpace D]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def lift (D : Type) [TopologicalSpace D] (f : E → F) (hf : Continuous f) :
    C(D, E) → C(D, F) := fun u => ⟨f ∘ u, hf.comp u.continuous⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma lift_cont (f : E → F) (hf : Continuous f) : Continuous (lift D f hf) := by
  let g : C(C(D,E) × D, F) := ⟨fun p => f (p.1 p.2), hf.comp continuous_eval⟩
  exact g.curry.continuous

def act (A : C(D,E →L[ℝ] F)) (h : C(D,E)) : C(D,F) :=
  ⟨fun x => A x (h x), A.continuous.clm_apply h.continuous⟩

def actL (D : Type) [TopologicalSpace D] [CompactSpace D] :
    C(D,E →L[ℝ] F) →L[ℝ] C(D,E) →L[ℝ] C(D,F) :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (act (E := E) (F := F) (D := D))
    (fun _ _ _ => by ext; rfl) (fun _ _ _ => by ext; rfl)
    (fun A u v => by ext x; exact map_add (A x) _ _)
    (fun a A u => by ext x; exact map_smul (A x) _ _)) 1 (by
      intro A u
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
      exact ((A x).le_opNorm (u x)).trans (mul_le_mul (A.norm_coe_le_norm x)
        (u.norm_coe_le_norm x) (norm_nonneg (u x)) ((norm_nonneg (A x)).trans (A.norm_coe_le_norm x))))

lemma lift_deriv {f : E → F} (hf : ContDiff ℝ ∞ f) (u : C(D,E)) :
    HasFDerivAt (lift D f hf.continuous)
      (actL D (lift D (fderiv ℝ f) (hf.continuous_fderiv (by simp)) u)) u := by
  have hc := hf.continuous_fderiv (by simp)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨δ,hd,hb⟩ := Metric.continuousAt_iff.mp
    ((lift_cont (D := D) (fderiv ℝ f) hc).continuousAt (x := u)) ε he
  filter_upwards [ball_mem_nhds u hd] with w hw
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have hbound : ∀ y ∈ ball (u t) δ, ‖fderiv ℝ f y - fderiv ℝ f (u t)‖ ≤ ε := by
    intro y hy
    let v := u + ContinuousMap.const D (y - u t)
    have hdv : dist v u < δ := by
      rw [dist_eq_norm, show v-u = ContinuousMap.const D (y - u t) from add_sub_cancel_left _ _]
      exact ((ContinuousMap.norm_le _ (norm_nonneg (y-u t))).mpr fun _ => le_rfl).trans_lt
        (by rwa [← dist_eq_norm])
    have htv : v t = y := by simp [v]
    have ht := (lift D (fderiv ℝ f) hc v - lift D (fderiv ℝ f) hc u).norm_coe_le_norm t
    have hr := ht.trans ((dist_eq_norm _ _).symm.le.trans (hb hdv).le)
    change ‖fderiv ℝ f (v t) - fderiv ℝ f (u t)‖ ≤ ε at hr
    rwa [htv] at hr
  have hh : w t ∈ ball (u t) δ := by
    rw [mem_ball,dist_eq_norm]
    exact ((w-u).norm_coe_le_norm t).trans_lt (by rwa [← dist_eq_norm])
  exact ((convex_ball (u t) δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun x _ => hf.differentiable (by simp) x) hbound (mem_ball_self hd) hh).trans
      (mul_le_mul_of_nonneg_left ((w-u).norm_coe_le_norm t) he.le)

theorem lift_smooth {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (lift D f hf.continuous) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero => simpa using (lift_cont (D := D) f hf.continuous)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun u => (lift_deriv hf u).differentiableAt, by simp, ?_⟩
    have ht : fderiv ℝ (lift D f hf.continuous) =
        (actL D) ∘ (lift D (fderiv ℝ f) (hf.continuous_fderiv (by simp))) :=
      funext fun u => (lift_deriv hf u).fderiv
    rw [ht]
    exact (actL (E := E) (F := F) D).contDiff.comp (ih (hf.fderiv_right (by simp)))

end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
