import JSPPenrose.AMOuterWeightOrder

/-! Cartesian derivatives indexed by words, with commutation on smooth germs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

def part : List I → Field → Field
  | [] => id
  | i :: w => fun f => part w (pd i f)

@[simp] theorem part_nil (f : Field) : part [] f = f := rfl
@[simp] theorem part_cons (i : I) (w : List I) (f : Field) :
    part (i :: w) f = part w (pd i f) := rfl

variable {f g : Field} {p : SpatialPoint} {u v w : List I}

theorem part_germ (w : List I) (hf : Germ f p) : Germ (part w f) p := by
  induction w generalizing f with
  | nil => exact hf
  | cons i w ih => exact ih (hf.pdiff i)

theorem part_congr (w : List I) (he : f =ᶠ[𝓝 p] g) : part w f =ᶠ[𝓝 p] part w g := by
  induction w generalizing f g with
  | nil => exact he
  | cons i w ih => exact ih (pd_congr he i)

theorem part_append (u v : List I) (f : Field) : part (u ++ v) f = part v (part u f) := by
  induction u generalizing f with
  | nil => rfl
  | cons i w ih => exact ih (pd i f)

theorem part_comm (w : List I) (hf : Germ f p) (i : I) :
    part w (pd i f) =ᶠ[𝓝 p] pd i (part w f) := by
  induction w generalizing f with
  | nil => exact EventuallyEq.rfl
  | cons j w ih =>
    exact (part_congr w (pd_comm_near hf j i)).trans (ih (hf.pdiff j))

theorem part_const (w : List I) (a : ℝ) :
    part w (fun _ => a) = fun _ => if w = [] then a else 0 := by
  induction w generalizing a with
  | nil => simp
  | cons i w ih =>
    rw [part_cons,show pd i (fun _ => a) = fun _ => 0 from funext (pd_const _ _),ih]
    simp

theorem part_add (w : List I) (hf : Germ f p) (hg : Germ g p) :
    part w (fun y => f y + g y) p = part w f p + part w g p := by
  induction w generalizing f g with
  | nil => rfl
  | cons i w ih =>
    have he : pd i (fun y => f y + g y) =ᶠ[𝓝 p] fun y => pd i f y + pd i g y :=
      (hf.near.and hg.near).mono fun _ h => pd_add h.1 h.2 _
    exact (part_congr w he).self_of_nhds.trans (ih (hf.pdiff i) (hg.pdiff i))

theorem part_sub (w : List I) (hf : Germ f p) (hg : Germ g p) :
    part w (fun y => f y - g y) p = part w f p - part w g p := by
  induction w generalizing f g with
  | nil => rfl
  | cons i w ih =>
    have he : pd i (fun y => f y - g y) =ᶠ[𝓝 p] fun y => pd i f y - pd i g y :=
      (hf.near.and hg.near).mono fun _ h => pd_sub h.1 h.2 _
    exact (part_congr w he).self_of_nhds.trans (ih (hf.pdiff i) (hg.pdiff i))

theorem pd_word_sum {x : SpatialPoint} {ι : Type*} [Fintype ι] {g : ι → Field} (h : ∀ i, Germ (g i) x) (a : I) :
    pd a (fun y => ∑ i, g i y) x = ∑ i, pd a (g i) x :=
  partialDerivative_sum Finset.univ (fun i _ => (h i).diff) _

theorem part_sum {ι : Type*} [Fintype ι] {F : ι → Field} (w : List I)
    (hf : ∀ i, Germ (F i) p) :
    part w (fun y => ∑ i, F i y) p = ∑ i, part w (F i) p := by
  induction w generalizing F with
  | nil => rfl
  | cons i w ih =>
    have he : pd i (fun y => ∑ j, F j y) =ᶠ[𝓝 p] fun y => ∑ j, pd i (F j) y :=
      (eventually_all.mpr (fun j => (hf j).near)).mono fun _ h => pd_word_sum h i
    exact (part_congr w he).self_of_nhds.trans
      (ih (F:=fun j => pd i (F j)) (fun j => (hf j).pdiff i))

theorem part_mul_cons (i : I) (w : List I) (hf : Germ f p) (hg : Germ g p) :
    part (i::w) (fun y => f y * g y) p =
      part w (fun y => pd i f y * g y) p + part w (fun y => f y * pd i g y) p := by
  have he : pd i (fun y => f y * g y) =ᶠ[𝓝 p]
      fun y => pd i f y * g y + f y * pd i g y :=
    (hf.near.and hg.near).mono fun _ h => pd_mul h.1 h.2 _
  exact (part_congr w he).self_of_nhds.trans
    (part_add w ((hf.pdiff i).mul hg) (hf.mul (hg.pdiff i)))

theorem part_two (w : List I) (hf : Germ f p) (i j : I) :
    part w (fun y => hess f y i j) p = hess (part w f) p i j :=
  ((part_comm w (hf.pdiff i) j).trans (pd_congr (part_comm w hf i) j)).self_of_nhds

end Higher

end JSPPenrose.AMOuter.Curvature
