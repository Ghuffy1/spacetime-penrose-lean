import JSPPenrose.AMOuterLocalBranches

/-! Gluing local lifts over a convex ball, including across its rim. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff

namespace Continuation
variable {R : Relation} {g h : Field} {p x y : SpatialPoint} {r s t a b : ℝ}
    {U V : Set SpatialPoint}

theorem bridge (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hx : x ∈ closedBall (0:SpatialPoint) r) (hy : y ∈ closedBall (0:SpatialPoint) r)
    (hp : p ∈ ball x s ∩ ball y t) :
    ∃ q ∈ ball (0:SpatialPoint) r, q ∈ ball x s ∩ ball y t := by
  have hd : dist x y < s+t := dist_lt_add_of_nonempty_ball_inter_ball ⟨p,hp⟩
  let a := s/(s+t)
  have hst : 0 < s+t := by positivity
  have ha : 0 < a := by unfold a; positivity
  have ha' : 1-a = t/(s+t) := by unfold a; field_simp; ring
  have ha1 : 0 < 1-a := by rw [ha']; positivity
  let z := AffineMap.lineMap x y a
  have hz : z ∈ closure (ball (0:SpatialPoint) r) := by
    rw [closure_ball _ hr.ne']
    exact (convex_closedBall _ _).lineMap_mem hx hy ⟨ha.le,by linarith⟩
  have h1 : z ∈ ball x s := by
    unfold z
    rw [mem_ball,dist_lineMap_left,
      Real.norm_eq_abs, abs_of_pos ha]
    exact (mul_lt_mul_of_pos_left hd ha).trans_eq (div_mul_cancel₀ _ hst.ne')
  have h2 : z ∈ ball y t := by
    unfold z
    rw [mem_ball,dist_lineMap_right,Real.norm_eq_abs,abs_of_pos ha1,ha']
    exact (mul_lt_mul_of_pos_left hd (by positivity : 0 < t/(s+t))).trans_eq
      (div_mul_cancel₀ _ hst.ne')
  obtain ⟨q,hq,hq'⟩ := mem_closure_iff_nhds.mp hz _
    ((isOpen_ball.inter isOpen_ball).mem_nhds (show z ∈ ball x s ∩ ball y t from ⟨h1,h2⟩))
  exact ⟨q,hq',hq⟩

theorem Branch.glue {ι : Type*} {U : ι → Set SpatialPoint} {G : ι → Field}
    (ho : ∀ i, IsOpen (U i)) (hb : ∀ i, Branch R (U i) (G i))
    (hc : ∀ i j, EqOn (G i) (G j) (U i ∩ U j)) :
    ∃ g : Field, Branch R (⋃ i, U i) g ∧ ∀ i, EqOn g (G i) (U i) := by
  classical
  let g : Field := fun p => if h : p ∈ ⋃ i, U i then G (mem_iUnion.mp h).choose p else 0
  have he (i) : EqOn g (G i) (U i) := by
    intro x hx
    have hu : x ∈ ⋃ i, U i := mem_iUnion.mpr ⟨i,hx⟩
    unfold g
    rw [dif_pos hu]
    exact hc _ i ⟨(mem_iUnion.mp hu).choose_spec,hx⟩
  refine ⟨g,?_,he⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have ht : g =ᶠ[𝓝 x] G i := Filter.mem_of_superset ((ho i).mem_nhds hi) (he i)
  exact ⟨(hb i x hi).1.congr ht.symm,by rw [he i hi]; exact (hb i x hi).2⟩

theorem Local.glue_rim (A : Local R) (hr : 0 < r)
    (h : ∀ x ∈ closedBall (0:SpatialPoint) r, ∃ s : ℝ, 0 < s ∧ ∃ u : Field,
      Branch R (ball x s) u ∧ EqOn u g (ball x s ∩ ball 0 r)) :
    ∃ V, IsOpen V ∧ closedBall (0:SpatialPoint) r ⊆ V ∧ ∃ u : Field, Branch R V u ∧
      EqOn u g (ball 0 r) := by
  let B := closedBall (0:SpatialPoint) r
  choose s hs u hu he using fun x : B => h x x.property
  let U := fun x : B => ball (x : SpatialPoint) (s x)
  have hc (x y : B) : EqOn (u x) (u y) (U x ∩ U y) := by
    intro p hp
    obtain ⟨q,hq,hq'⟩ := bridge hr (hs x) (hs y) x.property y.property hp
    exact A.overlap (hu x) (hu y) hq'
      ((he x ⟨hq'.1,hq⟩).trans (he y ⟨hq'.2,hq⟩).symm) hp
  obtain ⟨v,hv,he'⟩ := Branch.glue (U:=U) (G:=u) (fun _ => isOpen_ball) hu hc
  refine ⟨⋃ i, U i, isOpen_iUnion fun _ => isOpen_ball, ?_, v,hv,?_⟩
  · exact fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hs _)⟩
  intro x hx
  let y : B := ⟨x,ball_subset_closedBall hx⟩
  have hy : x ∈ U y := mem_ball_self (hs y)
  exact (he' y hy).trans (he y ⟨hy,hx⟩)

end Continuation

end JSPPenrose.AMOuter.Curvature
