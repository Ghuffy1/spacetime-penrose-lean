import JSPPenrose.ExteriorCoupledJet
import JSPPenrose.ExteriorTensorSecond

/-! The radius-normalized first derivative gives second-order decay through every smooth scalar function of the state. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian Bornology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {d : SpatialPoint → ℝ} {p q : ℝ}
variable {f : SpatialPoint → E} {g : SpatialPoint → F}
  {a : E} {b : F}

theorem SlowRate.radius_derivative (h : SlowRate (fun y => ‖y‖) p f) (i : SpatialIndex) :
    EndSmall (p+1) (fun y => fderiv ℝ f y (spatialDirection i)) := by
  apply (show Tendsto _ _ _ from h.slope h.diff i).congr'
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with y hy
  rw [smul_smul,Real.rpow_add hy,Real.rpow_one]

theorem scaled_second_chain {T : E → ℝ} (h : SlowJet (fun y => ‖y‖) (fun _ => f) a)
    (h₁ : ∀ i, SlowRate (fun y => ‖y‖) (p+1) (fun y => fderiv ℝ f y (spatialDirection i)))
    (ht : ContDiffAt ℝ 2 T a) (i j : SpatialIndex) :
    EndSmall (p+2) (partialD i (partialD j (T ∘ f))) := by
  rw [show p+2 = p+1+1 by ring]
  exact (SlowRate.chain h h.diff (h₁ j) ht).radius_derivative i

theorem rate_from_inverse_cube {u : SpatialPoint → ℝ} {B : ℝ}
    (hp : p < 1) (h : ∀ᶠ x in cocompact SpatialPoint, |u x| ≤ B/‖x‖^3) :
    EndSmall (p+1+1) u := by
  apply small_of_bound (C:=B) (show p+1+1 < 3 by linarith)
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs,radial,Real.rpow_neg (norm_nonneg _),Real.rpow_ofNat,← div_eq_mul_inv]
  exact hx

variable {D : Parameters} {U : Fields}

theorem state_second_rate (h : RegularEnd U D p) (hp : p < 1)
    (hg : TensorDecay 2 q (fun y => U.g y - 1)) (hq : p < q)
    {B : ℝ} (hb : ∀ᶠ x in cocompact SpatialPoint,
      (∀ i j, |partialD i (partialD j U.z) x| ≤ B/‖x‖^3) ∧
      ∀ i j k, |partialD i (partialD j (partialD k U.f)) x| ≤ B/‖x‖^3) :
    SlowJet (fun y => ‖y‖) (fun _ => U.state) (flat 0) ∧
    ∀ i, SlowRate (fun y => ‖y‖) (p+1) (fun y => fderiv ℝ U.state y (spatialDirection i)) := by
  have hd : ∀ᶠ x : SpatialPoint in cocompact SpatialPoint, |‖x‖| ≤ ‖x‖ :=
    Eventually.of_forall fun _ => le_of_eq (abs_of_nonneg (norm_nonneg _))
  have h₁ := SlowJet.radial h.state hd
    (h.solves.mono fun _ hx => hx.state_C1.differentiableAt one_ne_zero)
    (fun i => (h.derivative i).lower (by linarith [h.rate]))
  have h₂ := second_decay hg hq
  rw [show p+2=p+1+1 by ring] at h₂
  have h₃ := SlowRate.radial (metric_first_order_small hg hq).2 hd
    (h.solves.mono fun _ hx =>
      (hx.metric.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero)
    (fun i => h₂.axis i)
  refine ⟨h₁,fun i => ?_⟩
  have hv : EndSmall (p+1) (fun x => (grad U.z x i,hess U.f x i)) := by
    have hr := (h.derivative i).congr (h.solves.mono fun _ hx => hx.state_derivative i)
    exact hr.mono (Eventually.of_forall fun x => norm_snd_le (fderiv ℝ U.g x (spatialDirection i),grad U.z x i,hess U.f x i))
  have hz : SlowRate (fun y => ‖y‖) (p+1) (partialD i U.z) :=
    SlowRate.radial (hv.mono (Eventually.of_forall fun x => norm_fst_le (grad U.z x i,hess U.f x i))) hd
      (h.solves.mono fun _ hx => ((hx.second.fderiv_right (m:=1) (by norm_num)).clm_apply
        contDiffAt_const).differentiableAt one_ne_zero)
      (fun j => rate_from_inverse_cube hp (hb.mono fun _ hx => hx.1 j i))
  have hf (k) : SlowRate (fun y => ‖y‖) (p+1) (partialD i (partialD k U.f)) :=
    SlowRate.radial (hv.mono (Eventually.of_forall fun x =>
        (norm_le_pi_norm (hess U.f x i) k).trans (norm_snd_le (grad U.z x i,hess U.f x i)))) hd
      (h.solves.mono fun _ hx => (((first_component_regular hx.first k).fderiv_right (m:=1)
        (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero)
      (fun j => rate_from_inverse_cube hp (hb.mono fun _ hx => hx.2 j i k))
  apply ((h₃.at_axis i).prod (hz.prod (slow_pi hf))).congr
  exact h.solves.mono fun _ hx => (hx.state_derivative i).symm

end JSPPenrose.FixedProfileJet.Exterior
