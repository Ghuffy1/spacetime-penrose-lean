import JSPPenrose.AMOuterPressure
import JSPPenrose.AMOuterPrincipal

/-! The contributions of a fixed smooth background disappear on shrinking graph patches. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

structure Background where
  inv : I → I → Field
  conn : I → I → I → Field
  K : I → I → Field

structure Normalized (D : Background) (p : SpatialPoint) : Prop where
  metric : ∀ i j, Germ (D.inv i j) p
  orth : ∀ i j, D.inv i j p = eye i j
  christ : ∀ i j k, Germ (D.conn i j k) p
  smoothK : ∀ i j, Germ (D.K i j) p

def diff (D : Background) (i j : I) : Field := fun z => D.inv i j z - eye i j

def perturb (D : Background) (L : ℕ → Plane) (h : Seq)
    (x : ℕ → SpatialPoint) (r u t : ℕ → ℝ) : Perturbation where
  tang i j n z := ∑ k, ∑ l, pull (position x r L h) (diff D k l) n z * (L n).U i k * (L n).U j l
  mixed i n z := ∑ k, ∑ l,
    pull (position x r L h) (diff D k l) n z * (L n).U i k * normal L h l n z
  normal n z := ∑ k, ∑ l,
    pull (position x r L h) (diff D k l) n z * normal L h k n z * normal L h l n z
  connect i j n z := ∑ k, ∑ l, ∑ m,
    r n * pull (position x r L h) (D.conn m k l) n z *
      axis L h i k n z * axis L h j l n z * normal L h m n z
  tensor i j n z := ∑ k, ∑ l,
    r n * pull (position x r L h) (D.K k l) n z * axis L h i k n z * axis L h j l n z
  press := cap L h u t

variable {h d : Seq} {L : ℕ → Plane} {n : ℕ} {p : SpatialPoint}
    {x : ℕ → SpatialPoint} {r u t : ℕ → ℝ}
    {A B U : V₂} {T : V₃} {w y N : V₁} {l : ℝ}
variable {D : Background} {ν : ℕ → ℝ}

theorem Patch.perturb (S : Patch L h d A T y B w l U N) (H : Normalized D p) (hr : Lim r 0)
    (hx : ∀ i, Lim (fun n => x n i) (p i)) (hu : Lim u 0)
    (ht : Lim t 0) (hd : Lim (fun n => t n / d n 0) 0) :
    Small (vseq L) d (Curvature.perturb D L h x r u t) := by
  have hX := S.shrink hr hx
  have hG (k l : I) : Vanish (vseq L) d (pull (position x r L h) (diff D k l)) :=
    hX.vanish ((H.metric k l).sub (germ_const _ _)) (by simp [diff,H.orth])
  have hU (i k : I) := Controlled.const (v:=vseq L) (d:=d) (S.lu i k)
  have hc := Vanish.const (v:=vseq L) (d:=d) hr
  refine ⟨fun i j => ?_,fun i => ?_,?_,fun i j => ?_,fun i j => ?_,S.pressure hu ht hd⟩
  · exact Vanish.sum fun k => Vanish.sum fun l =>
      ((hG k l).mul (hU i k)).mul (hU j l)
  · exact Vanish.sum fun k => Vanish.sum fun l =>
      ((hG k l).mul (hU i k)).mul (S.normal l)
  · exact Vanish.sum fun k => Vanish.sum fun l =>
      ((hG k l).mul (S.normal k)).mul (S.normal l)
  · exact Vanish.sum fun k => Vanish.sum fun l => Vanish.sum fun m =>
      (((hc.mul (hX.control (H.christ m k l))).mul (S.axis i k)).mul (S.axis j l)).mul (S.normal m)
  · exact Vanish.sum fun k => Vanish.sum fun l =>
      ((hc.mul (hX.control (H.smoothK k l))).mul (S.axis i k)).mul (S.axis j l)

end JSPPenrose.AMOuter.Curvature
