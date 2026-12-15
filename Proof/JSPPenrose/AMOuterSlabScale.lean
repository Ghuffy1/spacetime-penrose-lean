import JSPPenrose.AMOuterSlabTrace
import JSPPenrose.AMOuterSaddleTrace

/-! Normalized radial variables for a saddle cutoff, including the regularized graph denominator. -/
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

def head (d : SpatialPoint →L[ℝ] ℝ) (y : SpatialPoint) := 1 - saddle 0 d y

def blade (d : SpatialPoint →L[ℝ] ℝ) (y : SpatialPoint) := grad (saddle 0 d) y

def length (G : V₂) (d : SpatialPoint →L[ℝ] ℝ) (y : SpatialPoint) :=
  Real.sqrt (head d y ^ 4 + bil G (blade d y) (blade d y))

def projectedSlope (G : V₂) (d : SpatialPoint →L[ℝ] ℝ) (y : SpatialPoint) :=
  (length G d y)⁻¹ • mv G (blade d y)

theorem blade_scale (p : SpatialPoint) (d : SpatialPoint →L[ℝ] ℝ)
    (ρ : ℝ) (y : SpatialPoint) :
    grad (saddle p d) (p + ρ • y) = ρ • blade d y := by
  ext i
  simp only [blade,grad,pd_saddle,PiLp.add_apply,PiLp.smul_apply,PiLp.zero_apply,
    Pi.smul_apply,smul_eq_mul,sub_zero,add_sub_cancel_left,map_smul]
  ring

theorem rim_scale (p : SpatialPoint) (d : SpatialPoint →L[ℝ] ℝ)
    (ρ : ℝ) (y : SpatialPoint) :
    rim p d ρ (p + ρ • y) = ρ^2 * head d y := by
  simp only [rim,head,saddle,sub_zero,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    map_smul,smul_eq_mul,mul_pow,sq_abs]
  ring

theorem ratio_scale (p : SpatialPoint) (d : SpatialPoint →L[ℝ] ℝ)
    (hρ : 0 < ρ) (y : SpatialPoint) :
    ratio p d ρ (p + ρ • y) = ρ * head d y ^ 2 := by
  rw [ratio,rim_scale]
  field_simp

theorem hess_saddle (p : SpatialPoint) (d : SpatialPoint →L[ℝ] ℝ) (z : SpatialPoint) :
    hess (saddle p d) z = (2:ℝ) • eye - (16:ℝ) • ot (slope d) (slope d) := by
  ext i j
  change pd j (pd i (saddle p d)) z =
    2 * eye i j - 16 * (slope d i * slope d j)
  simp only [pd_saddle_two,Sheets.slope]; ring

theorem length_eq (h : head d y ^ 2 • X = blade d y) (G : V₂) :
    length G d y = head d y ^ 2 * Real.sqrt (Wsq G X) := by
  rw [length,← h,bil_smul_left,bil_smul_right,
    show head d y ^ 4 + head d y ^ 2 * (head d y ^ 2 * bil G X X) =
      (head d y ^ 2)^2 * Wsq G X by unfold Wsq; ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)]

theorem slope_eq (h : head d y ^ 2 • X = blade d y) (hq : 0 < head d y) (G : V₂) :
    projectedSlope G d y = (Real.sqrt (Wsq G X))⁻¹ • mv G X := by
  have hm : mv G (head d y ^ 2 • X) = head d y ^ 2 • mv G X :=
    funext fun _ => d₁_smul_right _ _ _
  rw [projectedSlope,length_eq h,← h,hm,smul_smul,mul_inv,mul_right_comm,inv_mul_cancel₀
    (pow_ne_zero 2 hq.ne'),one_mul]

theorem projected_trace (h : head d y ^ 2 • X = blade d y) (hq : 0 < head d y)
    (hg : Positive G) (H : V₂) (ν : ℝ) :
    - d₂ (baseOp G X ν) H = (1 + ν * Real.sqrt (Wsq G X)) * (- d₂ G H) +
      bil H (projectedSlope G d y) (projectedSlope G d y) := by
  rw [slope_eq h hq,bil_smul_left,bil_smul_right,baseOp,d₂_add_left,d₂_smul_left,
    graphInv,d₂_sub_left,d₂_smul_left,d₂_comm (ot _ _),d₂_ot,← bil,
    ← mul_assoc (Real.sqrt (Wsq G X))⁻¹,← sq,inv_pow,Real.sq_sqrt (Wsq_pos hg X).le]
  ring

end Slab

end Pinning

end JSPPenrose.AMOuter.Curvature
