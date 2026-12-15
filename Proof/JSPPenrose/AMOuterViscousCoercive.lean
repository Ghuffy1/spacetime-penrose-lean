import JSPPenrose.AMOuterCoercive

/-! Nonnegative viscosity preserves ellipticity in a rotated graph patch. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

variable {X : V₁} {L : Plane} {G : V₂} {ν c : ℝ}

theorem frameOp_lower (hc : 0 < c) (h : coercive (tangentInv L X G) c)
    (hν : 0 ≤ ν) (hd : 0 < num L X) (hℓ : 0 < ambientLength L X G) :
    coercive (frameOp L X G ν) c := by
  let ℓ := ambientLength L X G
  let a := ν / num L X ^ 1 * Real.sqrt ℓ
  let b := ν / num L X ^ 3 * Real.sqrt ℓ * ℓ
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b ℓ; positivity
  have he : frameOp L X G ν = tangentInv L X G +
      (a • tangentInv L X G + b • ot (vertTang L X G) (vertTang L X G)) := by
    ext i j
    simp only [frameOp,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ot,a,b,ℓ,mul_assoc]
  rw [he]
  intro v
  rw [bil_add,bil_add,bil_smul,bil_smul,bil_ot]
  refine (h v).trans (le_add_of_nonneg_right (add_nonneg
    (mul_nonneg ha ((mul_nonneg hc.le (d₁_nonneg _)).trans (h v))) ?_))
  exact mul_nonneg hb (mul_self_nonneg _)

end Higher

end JSPPenrose.AMOuter.Curvature
