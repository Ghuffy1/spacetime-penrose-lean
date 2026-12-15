import JSPPenrose.AMOuterOperator
import JSPPenrose.AMOuterClipped
import JSPPenrose.AMOuterAmbientEq

/-! The coordinate capillary operator is positive and has uniformly bounded action on the graph gradient. -/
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

def Positive (G : V₂) := ∀ v, 0 ≤ bil G v v

theorem Wsq_pos (hg : Positive G) (X : V₁) : 0 < Wsq G X :=
  add_pos_of_pos_of_nonneg one_pos (hg X)

theorem base_positive (hg : Positive G) (hs : Sym G) (X : V₁) (hν : 0 ≤ ν) :
    Positive (baseOp G X ν) := by
  intro Y
  rw [baseOp,bil_add,bil_smul,bil_graphInv]
  refine add_nonneg ?_ (mul_nonneg (by positivity) (hg _))
  let t := bil G Y X / Wsq G X
  suffices ht : bil G (Y - t • X) (Y - t • X) + t^2 =
      bil G Y Y - (Wsq G X)⁻¹*(bil G Y X * bil G Y X) from
    (add_nonneg (hg (Y - t • X)) (sq_nonneg t)).trans_eq ht
  have hw := Wsq_pos hg X
  rw [bil_sub_left,bil_sub_right,bil_smul_left,bil_sub_right,bil_smul_right,bil_smul_right,
    hs.bilinear X Y]
  unfold t
  field_simp
  unfold Wsq
  ring

theorem base_axis (hg : Positive G)
    (hν : 0 ≤ ν) (hv : ν * Real.sqrt (Wsq G X) ^ 3 ≤ 1) :
    bil (baseOp G X ν) X X ≤ 2 := by
  have hw := Wsq_pos hg X
  have hb : bil G X X ≤ Wsq G X := le_add_of_nonneg_left zero_le_one
  have h₁ : bil G X X - (Wsq G X)⁻¹ * (bil G X X * bil G X X) ≤ 1 := by
    rw [← div_eq_inv_mul,sub_le_comm,le_div_iff₀ hw]
    unfold Wsq at *
    nlinarith only [hg X]
  have h₂ : ν * Real.sqrt (Wsq G X) * bil G X X ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
    rwa [pow_succ,Real.sq_sqrt hw.le,mul_comm (Wsq G X),← mul_assoc] at hv
  rw [baseOp,bil_add,bil_graphInv,bil_smul]
  linarith only [h₁,h₂]

structure Lower (D : Background) (u : Field) (ν M : ℝ) (z : SpatialPoint) : Prop where
  reg : Germ u z
  pos : Positive (invAt D z)
  sym : Sym (invAt D z)
  visc : 0 ≤ ν
  small : ν * Real.sqrt (Wsq (invAt D z) (grad u z)) ^ 3 ≤ 1
  inequality : -M * Real.sqrt (Wsq (invAt D z) (grad u z)) ≤
    d₂ (baseOp (invAt D z) (grad u z) ν) (hess u z - gammaAt D z (grad u z))

end Slab

end Pinning

end JSPPenrose.AMOuter.Curvature
