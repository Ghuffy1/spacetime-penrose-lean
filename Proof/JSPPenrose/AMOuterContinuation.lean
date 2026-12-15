import JSPPenrose.AMOuterBranchExtend

/-! Uniform continuation by exhaustion of the parameter ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff

namespace Continuation
variable {R : Relation} {g h : Field} {p x y : SpatialPoint} {r s t a b : ℝ}
    {U V : Set SpatialPoint}

theorem Local.over_ball (A : Local R) (h0 : R 0 a) (ht : 0 < t)
    (hcont : ∀ r, 0 < r → r ≤ t → ∀ g : Field, g 0 = a →
      Branch R (ball 0 r) g → KeepsInside R r g) :
    ∃ g : Field, g 0 = a ∧ Branch R (ball 0 t) g := by
  let S : Set ℝ := {r | 0 < r ∧ r ≤ t ∧ ∃ g : Field, g 0 = a ∧ Branch R (ball 0 r) g}
  have hne : S.Nonempty := by
    obtain ⟨s,hs,g,hg,hb⟩ := A.lift 0 a h0
    exact ⟨min s t,lt_min hs ht,min_le_right _ _,g,hg,
      hb.mono (ball_subset_ball (min_le_left _ _))⟩
  have hu : t ∈ upperBounds S := fun _ h => h.2.1
  let u := sSup S
  have hle : u ≤ t := csSup_le hne hu
  have hp : 0 < u := by
    obtain ⟨r,hr⟩ := hne
    exact hr.1.trans_le (le_csSup ⟨t,hu⟩ hr)
  choose g hg hb using fun s : S => s.property.2.2
  have h0' (s : S) : (0:SpatialPoint) ∈ ball 0 (s : ℝ) := mem_ball_self s.property.1
  have he (s r : S) : EqOn (g s) (g r) (ball 0 (s:ℝ) ∩ ball 0 (r:ℝ)) :=
    A.overlap (hb s) (hb r) ⟨h0' s,h0' r⟩ ((hg s).trans (hg r).symm)
  obtain ⟨v,hv,hv'⟩ := Branch.glue (G:=g) (U:=fun s : S => ball 0 (s:ℝ))
    (fun _ => isOpen_ball) hb he
  have hsub : ball (0:SpatialPoint) u ⊆ ⋃ s : S, ball 0 (s:ℝ) := by
    intro x hx
    obtain ⟨r,hr,hd⟩ := exists_lt_of_lt_csSup hne (mem_ball.mp hx)
    exact mem_iUnion.mpr ⟨⟨r,hr⟩,mem_ball.mpr hd⟩
  have hzero : v 0 = a := by
    obtain ⟨r,hr⟩ := hne
    exact (hv' ⟨r,hr⟩ (h0' _)).trans (hg _)
  have hvb := hv.mono hsub
  obtain ⟨r,hr,h,hh,hh0⟩ := A.extend hp hvb (hcont u hp hle v hzero hvb)
  have ht' : t ≤ r := by
    by_contra! hlt
    exact hr.not_ge (le_csSup ⟨t,hu⟩ (show r ∈ S from
      ⟨hp.trans hr,hlt.le,h,hh0.trans hzero,hh⟩))
  exact ⟨h,hh0.trans hzero,hh.mono (ball_subset_ball ht')⟩

end Continuation

end JSPPenrose.AMOuter.Curvature
