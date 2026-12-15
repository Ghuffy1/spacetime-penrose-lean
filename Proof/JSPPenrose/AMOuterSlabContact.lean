import JSPPenrose.AMOuterSlabOperator

/-! First and second derivative inequalities at a displaced height contact. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric Higher
open scoped Topology ContDiff
namespace Pinning

namespace Slab
open Sheets

variable {G H A : V₂} {X Y Z : V₁} {D : Background}
    {p z y : SpatialPoint} {e : I} {d : SpatialPoint →L[ℝ] ℝ}
    {a b u f χ : Field} {ν M ρ δ s h t k W β : ℝ}

theorem grad_sub_const (hu : Germ u z) (t : ℝ) :
    grad (fun y => u y - t) z = grad u z := by
  ext i
  exact (pd_sub hu (germ_const _ t) i).trans (by rw [pd_const,sub_zero]; rfl)

theorem hess_const (t : ℝ) (z : SpatialPoint) : hess (fun _ => t) z = 0 := by
  ext i j
  change pd j (pd i (fun _ => t)) z = 0
  rw [show pd i (fun _ => t) = fun _ => 0 from funext (pd_const t i),pd_const]

theorem contact_gradient (hu : Germ u z) (hχ : Germ χ z) (hk : 0 < k)
    (hm : IsLocalMax (fun y => χ y * (u y - t)) z) (he : χ z * (u z - t) = k) :
    grad χ z = (-(χ z ^ 2 / k)) • grad u z := by
  have h := hm.hasFDerivAt_eq_zero (hχ.mul (hu.sub (germ_const _ t))).diff.hasFDerivAt
  have h₁ (i : I) : pd i (fun y => χ y * (u y - t)) z = 0 := by
    rw [pd,partialDerivative,h]; rfl
  ext i
  change pd i χ z = -(χ z ^ 2 / k) * pd i u z
  have hh := h₁ i
  rw [pd_mul hχ (hu.sub (germ_const _ t)),pd_sub hu (germ_const _ t),pd_const,sub_zero] at hh
  field_simp
  linarith only [congrArg (χ z * ·) hh,congrArg (pd i χ z * ·) he]

theorem contact_trace (hu : Germ u z) (hχ : Germ χ z) (hk : 0 < k)
    (hm : IsLocalMax (fun y => χ y * (u y - t)) z) (he : χ z * (u z - t) = k)
    (hp : 0 < χ z) (ha : Positive A) :
    op A χ z + χ z ^ 2 / k * op A u z ≤
      2 * (χ z ^ 3 / k^2) * bil A (grad u z) (grad u z) := by
  have hf := hu.sub (germ_const _ t)
  have hh := op_nonpos (hχ.mul hf) hm ha
  have ho : op A (fun y => u y - t) z = op A u z := by
    rw [op,hess_sub hu (germ_const _ _),hess_const,sub_zero]; rfl
  rw [op_mul A hχ hf,ho,grad_sub_const hu,contact_gradient hu hχ hk hm he,
    bil_smul_left,bil_smul_right] at hh
  have ht := mul_nonpos_of_nonneg_of_nonpos hp.le hh
  rw [mul_add,mul_add,mul_add,← mul_assoc,he] at ht
  field_simp at ht ⊢
  linarith only [ht]

theorem gamma_scale (D : Background) (z : SpatialPoint) (X : V₁) (t : ℝ) :
    gammaAt D z (t • X) = t • gammaAt D z X := by
  ext i j
  simp only [gammaAt,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

def rim (p : SpatialPoint) (d : SpatialPoint →L[ℝ] ℝ) (ρ : ℝ) (z : SpatialPoint) :=
  ρ^2 - saddle p d z

theorem rim_germ (p : SpatialPoint) (d : SpatialPoint →L[ℝ] ℝ) (ρ : ℝ) (z : SpatialPoint) :
    Germ (rim p d ρ) z :=
  (germ_const _ _).sub (show Germ (saddle p d) z from
    Eventually.of_forall fun _ => (saddle_smooth p d).contDiffAt)

theorem rim_gradient (p : SpatialPoint) (d : SpatialPoint →L[ℝ] ℝ) (ρ : ℝ) (z : SpatialPoint) :
    grad (rim p d ρ) z = - grad (saddle p d) z := by
  have hg : Germ (saddle p d) z := Eventually.of_forall fun _ => (saddle_smooth p d).contDiffAt
  ext i
  exact (pd_sub (germ_const _ (ρ^2)) hg i).trans (by rw [pd_const,zero_sub]; rfl)

theorem rim_hess (p : SpatialPoint) (d : SpatialPoint →L[ℝ] ℝ) (ρ : ℝ) (z : SpatialPoint) :
    hess (rim p d ρ) z = - hess (saddle p d) z := by
  have hg : Germ (saddle p d) z := Eventually.of_forall fun _ => (saddle_smooth p d).contDiffAt
  rw [show rim p d ρ = (fun y => ρ^2 - saddle p d y) from rfl,
      hess_sub (germ_const _ _) hg,hess_const,zero_sub]

end Slab

end Pinning

end JSPPenrose.AMOuter.Curvature
