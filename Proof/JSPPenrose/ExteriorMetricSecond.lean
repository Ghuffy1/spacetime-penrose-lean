import JSPPenrose.ExteriorSlowRadius

/-! Translate metric tensor decay into little-o estimates on the first, second and third Fréchet derivatives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {g : TensorField} {p q : ℝ}

theorem subtract_flat (g : TensorField) : fderiv ℝ (fun y => g y - 1) = fderiv ℝ g := by
  ext x
  rw [fderiv_sub_const]

theorem second_decay (h : TensorDecay 2 q (fun y => g y - 1)) (hp : p < q) :
    EndSmall (p+2) (fderiv ℝ (fderiv ℝ g)) := by
  obtain ⟨C,_,R,_,hb⟩ := h
  apply small_of_bound (C:=C) (add_lt_add_left hp 2)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with x hx
  have hh := hb (1+1) le_rfl x hx
  rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at hh
  rw [subtract_flat] at hh
  norm_num [radial] at hh ⊢
  exact hh

theorem second_small_metric {U : Fields} {D : Parameters} (h : RegularEnd U D (1/2))
    (hg : TensorDecay 2 q (fun y => U.g y - 1)) (hq : 1/2 < q) :
    EndSmall (3/2) (fderiv ℝ U.g) ∧ EndSmall (5/2) (fderiv ℝ (fderiv ℝ U.g)) ∧
    ∀ᶠ x in cocompact SpatialPoint, DifferentiableAt ℝ (fderiv ℝ U.g) x ∧
      DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ U.g)) x := by
  have h₁ := (metric_first_order_small hg hq).2
  have h₂ := second_decay hg hq
  rw [show (1:ℝ)/2+1 = 3/2 by norm_num] at h₁
  rw [show (1:ℝ)/2+2 = 5/2 by norm_num] at h₂
  refine ⟨h₁,h₂,h.solves.mono fun x hx => ?_⟩
  have k := hx.metric.fderiv_right (m:=2) (by simp)
  exact ⟨k.differentiableAt (by norm_num),(k.fderiv_right (m:=1)
    (by norm_num)).differentiableAt one_ne_zero⟩

end JSPPenrose.FixedProfileJet.Exterior
