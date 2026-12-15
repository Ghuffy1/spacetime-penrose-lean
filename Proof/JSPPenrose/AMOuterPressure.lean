import JSPPenrose.AMOuterCoordinates
import JSPPenrose.AMOuterShrink
import JSPPenrose.AMOuterViscosity

/-! The antihomogeneous scaling of the capillary term on a rotating graph frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

def cap (L : ℕ → Plane) (h : Seq) (u t : ℕ → ℝ) : Seq :=
  fun n z => u n - t n * time L h n z

variable {h d : Seq} {L : ℕ → Plane} {n : ℕ} {p : SpatialPoint}
    {x : ℕ → SpatialPoint} {r u t : ℕ → ℝ}
    {A B U : V₂} {T : V₃} {w y N : V₁} {l : ℝ}

theorem Patch.shrink (S : Patch L h d A T y B w l U N) (hr : Lim r 0)
    (hx : ∀ i, Lim (fun n => x n i) (p i)) :
    Shrink (vseq L) d (position x r L h) p := by
  constructor
  · intro k
    have ht := (J₂.const (hx k)).add ((J₂.const hr).zero_mul (S.offset k))
    exact ht.rewrite (by simp) (by simp) (by simp)
  · intro k
    have hh := hr.mul (S.ln k)
    rw [zero_mul] at hh
    refine (J₁.const hh).congr ?_
    filter_upwards [S.smooth,S.germ,S.pos] with n hn kn hp
    filter_upwards [hn.near,kn.nonzero hp.ne'] with z hz kz
    exact (trans_position hz S.ae kz k).symm

theorem trans_cap (hs : Germ (h n) p) (ha : d = angle h (vseq L) (aseq L))
    (hd : d n p ≠ 0) :
    trans (vseq L) d (cap L h u t) n p = t n / d n p - t n * (L n).a := by
  have he : Germ (time L h n) p := (line_germ _ _).add ((germ_const _ _).mul hs)
  have hi (i : I) : vseq L n i * der (cap L h u t) i n p =
      0 - t n * (vseq L n i * der (time L h) i n p) := by
    unfold cap der
    rw [pd_sub (germ_const _ _) ((germ_const _ _).mul he),pd_mul (germ_const _ _) he,
      pd_const,pd_const]
    ring
  have hh : trans (vseq L) d (cap L h u t) n p =
      0 - t n * trans (vseq L) d (time L h) n p := by
    simp only [trans,hi,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const_zero]
    ring
  rw [hh,trans_time hs ha hd]
  ring

theorem Patch.pressure (S : Patch L h d A T y B w l U N)
    (hu : Lim u 0) (ht : Lim t 0) (hd : Lim (fun n => t n / d n 0) 0) :
    Vanish (vseq L) d (cap L h u t) := by
  have he := (J₂.const hu).sub ((J₂.const ht).zero_mul S.time)
  have hl := ht.mul S.la
  rw [zero_mul] at hl
  have hh := (S.small_power (s:=t) (k:=1) (by simpa using hd)).toJ₁.sub (J₁.const hl)
  refine ⟨he.rewrite (by simp) (by simp) (by simp),(hh.rewrite (by simp) (by simp)).congr ?_⟩
  filter_upwards [S.smooth,S.germ,S.pos] with n hn kn hp
  filter_upwards [hn.near,kn.nonzero hp.ne'] with z hz kz
  rw [trans_cap hz S.ae kz]
  simp [singular,aseq]

end JSPPenrose.AMOuter.Curvature
