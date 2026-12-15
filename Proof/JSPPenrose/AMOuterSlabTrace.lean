import JSPPenrose.AMOuterSlabContact

/-! Contraction of the clipped saddle Hessian at contact. -/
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

def ratio (p : SpatialPoint) (d : SpatialPoint →L[ℝ] ℝ) (ρ : ℝ) (z : SpatialPoint) :=
  rim p d ρ z ^ 2 / ρ^3

def bent (D : Background) (p : SpatialPoint) (d : SpatialPoint →L[ℝ] ℝ)
    (z : SpatialPoint) :=
  hess (saddle p d) z - gammaAt D z (grad (saddle p d) z)

theorem Lower.contact (hu : Lower D u ν M z) (hρ : 0 < ρ)
    (hm : IsLocalMax (fun y => rim p d ρ y * (u y - t)) z)
    (he : rim p d ρ z * (u z - t) = ρ^3) (hp : 0 < rim p d ρ z) :
    ratio p d ρ z • grad u z = grad (saddle p d) z ∧
      -d₂ (baseOp (invAt D z) (grad u z) ν) (bent D p d z) -
        M * (ratio p d ρ z * Real.sqrt (Wsq (invAt D z) (grad u z))) ≤
        4 * (rim p d ρ z ^ 3 / (ρ^3)^2) := by
  have hk : 0 < ρ^3 := by positivity
  have hr := rim_germ p d ρ z
  have hd := contact_gradient hu.reg hr hk hm he
  rw [rim_gradient,neg_smul,neg_inj] at hd
  refine ⟨hd.symm,?_⟩
  have hh := contact_trace hu.reg hr hk hm he hp (base_positive hu.pos hu.sym (grad u z) hu.visc)
  have hB := base_axis hu.pos hu.visc hu.small
  have hn := hh.trans (mul_le_mul_of_nonneg_left hB (by positivity))
  have hpde := hu.inequality
  rw [d₂_sub_right] at hpde
  rw [op,rim_hess,← zero_sub,d₂_sub_right,show d₂ _ 0 = 0 by simp [d₂,d₁],op] at hn
  rw [bent,d₂_sub_right,hd,gamma_scale,d₂_smul_right,ratio]
  linarith only [hn,mul_le_mul_of_nonneg_left hpde
    (show 0 ≤ rim p d ρ z ^ 2 / ρ^3 by positivity)]

end Slab

end Pinning

end JSPPenrose.AMOuter.Curvature
