import JSPPenrose.AMOuterRated

/-! Composition, including compact families of ambient smooth coefficients. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

variable {S : Scale} {x : ℕ → SpatialPoint} {q k a b j : ℕ}
    {F G : Seq} {u v w : List I}

theorem Rated.zero (h : Regular x F) (hb : Weight S 0 (fun n => F n (x n))) :
    Rated S x q 0 F := by
  refine ⟨h,?_⟩
  intro w hw
  have he : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
  subst w
  rw [List.length_nil,Nat.zero_sub]; exact hb

theorem Rated.build (h : Regular x F) (hb : Weight S 0 (fun n => F n (x n)))
    (hd : ∀ i, Rated S x q k (fun n => pd i (F n))) :
    Rated S x (q+1) (k+1) F := by
  refine ⟨h,?_⟩
  intro w hw
  cases w with
  | nil => rw [List.length_nil,Nat.zero_sub]; exact hb
  | cons i w => rw [List.length_cons,Nat.add_sub_add_right]; exact (hd i).cost w (by simpa using hw)

theorem Rated.pow (h : Rated S x q k F) (m : ℕ) :
    Rated S x q k (fun n z => F n z ^ m) := by
  induction m with
  | zero => simpa using Rated.fixed S x q k 1
  | succ m ih => simpa only [pow_succ] using ih.mul h

theorem Rated.neg (h : Rated S x q k F) : Rated S x q k (fun n z => -F n z) := by
  simpa only [neg_one_mul] using (Rated.fixed S x q k (-1)).mul h

theorem Rated.compose {X : I → Seq} {f : Field} {U : Set SpatialPoint}
    (hX : ∀ i, Rated S x (q+1) k (X i))
    (hU : IsCompact U) (hf : ∀ y ∈ U, Germ f y)
    (h : ∀ᶠ n in atTop, atPoint X n (x n) ∈ U) :
    Rated S x (q+1) k (fun n z => f (atPoint X n z)) := by
  induction k generalizing f with
  | zero =>
    obtain ⟨C,hC⟩ := hU.exists_bound_of_continuousOn
      (f:=f) (fun y hy => (hf y hy).smooth.continuousAt.continuousWithinAt)
    refine Rated.zero ?_ (bounded _ (K:=C) ?_)
    · filter_upwards [h,eventually_all.mpr (fun i => (hX i).reg)]
        with n hn hx using atPoint_germ hx (hf _ hn)
    · exact h.mono fun _ hn => by simpa [Real.norm_eq_abs] using hC _ hn
  | succ k ih =>
    have hX' := fun i => (hX i).restrict le_rfl (Nat.le_succ k)
    have hh := ih hX' hf
    refine Rated.build hh.reg hh.value ?_
    intro i
    have hm (j : I) := (ih hX' (f:=pd j f) (fun y hy => (hf y hy).pdiff j)).restrict
      (Nat.le_succ q) le_rfl
    refine (Rated.sum (fun j => (hm j).mul ((hX j).pdiff i))).congr ?_
    filter_upwards [h,eventually_all.mpr (fun j => (hX j).reg)] with n hn hx
    have hc := (atPoint_smooth hx).continuousAt
    filter_upwards [eventually_all.mpr (fun j => (hx j).near),hc.eventually (hf _ hn).near]
      with z hz hfz using (pd_atPoint hz hfz i).symm

theorem Rated.coordinate (i : I) {T : Set SpatialPoint} (hT : IsCompact T)
    (h : ∀ᶠ n in atTop, x n ∈ T) : Rated S x q k (fun _ z => z i) := by
  obtain ⟨C,hC⟩ := hT.exists_bound_of_continuousOn
    (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.continuousOn
  refine ⟨Eventually.of_forall fun _ => coord_germ i _,?_⟩
  intro w hw
  cases w with
  | nil => exact (bounded S (K:=C) (F:=fun n => x n i)
      (h.mono fun n hn => by simpa [Real.norm_eq_abs] using hC _ hn)).mono (Nat.zero_le _)
  | cons j w =>
    rw [show values x (fun _ z => z i) (j::w) =
        (fun _ => if w = [] then eye i j else 0) by
      funext n
      simp only [values,part_cons,show pd j (fun z => z i) =
        (fun _ => eye i j) from funext (pd_coord j i),part_const]]
    exact (Higher.fixed S _).mono (Nat.zero_le _)

end Higher

end JSPPenrose.AMOuter.Curvature
