module
public import JSPPenrose.PhysicalHalfLp
@[expose] public section
noncomputable section
namespace JSPPenrose.FlatSeeley
open Filter Set
open scoped Topology ContDiff
set_option backward.isDefEq.respectTransparency false

abbrev E := SpatialPoint
abbrev V := E →L[ℝ] ℝ
abbrev H := E →L[ℝ] V
def n : E := spatialDirection 0
def coord : V := EuclideanSpace.proj 0
def upper : Set E := {x | 0 ≤ x 0}
def lower : Set E := {x | x 0 ≤ 0}

/-- Normal scaling, fixing all tangential coordinates. -/
def normalScale (t : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (t-1) • coord.smulRight n

theorem normalScale_apply (t : ℝ) (x : E) :
    normalScale t x = x + ((t-1)*(x 0)) • n := by
  simp [normalScale,coord,smul_smul]

@[simp] theorem normalScale_normal (t : ℝ) (x : E) : (normalScale t x) 0=t*x 0 := by
  rw [normalScale_apply]
  simp [n,spatialDirection]
  ring

theorem normalScale_face (t : ℝ) {x : E} (hx : x 0=0) : normalScale t x=x := by
  simp [normalScale_apply,hx]

/-- Three reflected samples preserving the complete second jet on the face. -/
def extend (f : E → ℝ) (x : E) :=
  if 0≤x 0 then f x else 6*f (normalScale (-1) x)-8*f (normalScale (-2) x)+3*f (normalScale (-3) x)

@[simp] theorem extend_upper (f : E → ℝ) {x : E} (hx : 0≤x 0) : extend f x=f x := ite_eq_left hx

private def pre (t : ℝ) : V →L[ℝ] V :=
  (ContinuousLinearMap.compL ℝ E E ℝ).flip (normalScale t)
private def pull (t : ℝ) (L : H) : H := (pre t).comp (L.comp (normalScale t))

private theorem first_match (L : V) :
    (6:ℝ) • pre (-1) L - (8:ℝ) • pre (-2) L + (3:ℝ) • pre (-3) L=L := by
  ext v
  change 6*L (normalScale (-1) v)-8*L (normalScale (-2) v)+3*L (normalScale (-3) v)=L v
  simp only [normalScale_apply,map_add,map_smul,smul_eq_mul]
  ring

private theorem second_match (L : H) :
    (6:ℝ) • pull (-1) L - (8:ℝ) • pull (-2) L + (3:ℝ) • pull (-3) L=L := by
  ext v w
  change 6*((L (normalScale (-1) v)) (normalScale (-1) w))-8*((L (normalScale (-2) v)) (normalScale (-2) w))+3*((L (normalScale (-3) v)) (normalScale (-3) w))=L v w
  simp only [normalScale_apply,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  ring

private theorem closed_upper : IsClosed upper := isClosed_le continuous_const coord.continuous
private theorem closed_lower : IsClosed lower := isClosed_le coord.continuous continuous_const
private theorem cover : upper ∪ lower = Set.univ := by
  ext x
  exact iff_of_true (le_total 0 (x 0)) (mem_univ _)

theorem upper_unique : UniqueDiffOn ℝ upper := by
  apply uniqueDiffOn_convex (convex_halfSpace_ge coord.isLinear 0)
  have hpos : IsOpen {x : E | 0<x 0} := isOpen_lt continuous_const coord.continuous
  have hsub : {x : E | 0<x 0} ⊆ upper := fun x hx => (show 0<x 0 from hx).le
  exact ⟨n,interior_maximal hsub hpos (by simp [n,spatialDirection])⟩

private theorem maps_lower (t : ℝ) (ht : t≤0) : MapsTo (normalScale t) lower upper := by
  intro x hx
  change 0 ≤ (normalScale t x) 0
  rw [normalScale_normal]
  exact mul_nonneg_of_nonpos_of_nonpos ht hx

private def combine {Y : Type*} (u v : E → Y) (x : E) : Y := if 0≤x 0 then u x else v x
private theorem combine_upper {Y : Type*} (u v : E → Y) : EqOn (combine u v) u upper :=
  fun _ hx => ite_eq_left hx
private theorem combine_lower {Y : Type*} (u v : E → Y) (same : ∀ x:E, x 0=0 → u x=v x) :
    EqOn (combine u v) v lower := by
  intro x hx
  by_cases h : 0≤x 0
  · exact (combine_upper u v h).trans (same x (le_antisymm hx h))
  · exact ite_eq_right h

private theorem combine_cont {Y : Type*} [TopologicalSpace Y] (u v : E → Y)
    (hu : ContinuousOn u upper) (hv : ContinuousOn v lower) (same : ∀ x:E, x 0=0 → u x=v x) :
    Continuous (combine u v) := by
  rw [← continuousOn_univ, ←cover]
  exact (hu.congr (combine_upper u v)).union_of_isClosed (hv.congr (combine_lower u v same)) closed_upper closed_lower

private theorem combine_deriv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (u v : E → Y) (P Q : E → E →L[ℝ] Y)
    (hu : ∀ x∈upper, HasFDerivWithinAt u (P x) upper x)
    (hv : ∀ x∈lower, HasFDerivWithinAt v (Q x) lower x)
    (same : ∀ x:E, x 0=0 → u x=v x) (jet : ∀ x:E, x 0=0 → P x=Q x) (x:E) :
    HasFDerivAt (combine u v) (combine P Q x) x := by
  have hup : HasFDerivWithinAt (combine u v) (combine P Q x) upper x := by
    by_cases hx : x∈upper
    · rw [combine_upper P Q hx]
      exact (hu x hx).congr' (combine_upper u v) hx
    · exact .of_notMem_closure (closed_upper.closure_eq.symm ▸ hx)
  have hlo : HasFDerivWithinAt (combine u v) (combine P Q x) lower x := by
    by_cases hx : x∈lower
    · rw [combine_lower P Q jet hx]
      exact (hv x hx).congr' (combine_lower u v same) hx
    · exact .of_notMem_closure (closed_lower.closure_eq.symm ▸ hx)
  exact (hup.union hlo).hasFDerivAt (cover ▸ Filter.univ_mem)

private def valueLo (f : E → ℝ) (x:E) :=
  6*f (normalScale (-1) x)-8*f (normalScale (-2) x)+3*f (normalScale (-3) x)
private def gradLo (P : E → V) (x:E) :=
  (6:ℝ) • pre (-1) (P (normalScale (-1) x))-(8:ℝ) • pre (-2) (P (normalScale (-2) x))+
  (3:ℝ) • pre (-3) (P (normalScale (-3) x))
private def hessLo (Q : E → H) (x:E) :=
  (6:ℝ) • pull (-1) (Q (normalScale (-1) x))-(8:ℝ) • pull (-2) (Q (normalScale (-2) x))+
  (3:ℝ) • pull (-3) (Q (normalScale (-3) x))
private theorem agree0 (f : E → ℝ) (x:E) (hx : x 0=0) : f x=valueLo f x := by
  simp only [valueLo,normalScale_face _ hx]
  ring
private theorem agree1 (P : E → V) (x:E) (hx : x 0=0) : P x=gradLo P x := by
  simpa only [gradLo,normalScale_face _ hx] using (first_match (P x)).symm
private theorem agree2 (Q : E → H) (x:E) (hx : x 0=0) : Q x=hessLo Q x := by
  simpa only [hessLo,normalScale_face _ hx] using (second_match (Q x)).symm

private theorem derivative0 (f : E → ℝ) (P : E → V)
    (hf : ∀ x∈upper, HasFDerivWithinAt f (P x) upper x)
    (x:E) (hx : x∈lower) : HasFDerivWithinAt (valueLo f) (gradLo P x) lower x := by
  have hd (t:ℝ) (ht:t≤0) : HasFDerivWithinAt (f ∘ normalScale t) (pre t (P (normalScale t x))) lower x :=
    (hf _ (maps_lower t ht hx)).comp x (normalScale t).hasFDerivAt.hasFDerivWithinAt (maps_lower t ht)
  exact (((hd (-1) (by norm_num)).const_smul (6:ℝ)).sub
    ((hd (-2) (by norm_num)).const_smul (8:ℝ))).add ((hd (-3) (by norm_num)).const_smul (3:ℝ))

private theorem derivative1 (P : E → V) (Q : E → H)
    (hP : ∀ x∈upper, HasFDerivWithinAt P (Q x) upper x)
    (x:E) (hx : x∈lower) : HasFDerivWithinAt (gradLo P) (hessLo Q x) lower x := by
  have hd (t:ℝ) (ht:t≤0) : HasFDerivWithinAt (pre t ∘ P ∘ normalScale t) (pull t (Q (normalScale t x))) lower x :=
    (pre t).hasFDerivAt.comp_hasFDerivWithinAt x ((hP _ (maps_lower t ht hx)).comp x (normalScale t).hasFDerivAt.hasFDerivWithinAt (maps_lower t ht))
  exact (((hd (-1) (by norm_num)).const_smul (6:ℝ)).sub
    ((hd (-2) (by norm_num)).const_smul (8:ℝ))).add ((hd (-3) (by norm_num)).const_smul (3:ℝ))

private theorem continuous2 (Q : E → H) (hQ : ContinuousOn Q upper) : ContinuousOn (hessLo Q) lower := by
  let _ : ContinuousAdd H := ContinuousLinearMap.isTopologicalAddGroup.toContinuousAdd
  have hc (t:ℝ) (ht:t≤0) : ContinuousOn (fun x => pull t (Q (normalScale t x))) lower := by
    have hR := hQ.comp (normalScale t).continuous.continuousOn (maps_lower t ht)
    exact continuousOn_const.clm_comp (hR.clm_comp continuousOn_const)
  have hw := (((hc (-1) (by norm_num)).const_smul (6:ℝ)).add
    ((hc (-2) (by norm_num)).const_smul (-8:ℝ))).add ((hc (-3) (by norm_num)).const_smul (3:ℝ))
  apply hw.congr
  intro x hx
  ext v w
  simp [hessLo]
  ring

/-- A one-sided C² profile has an ambient C² representative that agrees on the entire closed positive side. -/
theorem extend_contDiff_two {f : E → ℝ} (hf : ContDiffOn ℝ 2 f upper) : ContDiff ℝ 2 (extend f) := by
  let P := fderivWithin ℝ f upper
  let Q := fderivWithin ℝ P upper
  have hP : ContDiffOn ℝ 1 P upper := hf.fderivWithin upper_unique (by norm_num)
  have hQ : ContinuousOn Q upper := (hP.fderivWithin (m:=0) upper_unique (by norm_num)).continuousOn
  have hd0 (x:E) (hx : x∈upper) := (hf.differentiableOn (by norm_num) x hx).hasFDerivWithinAt
  have hd1 (x:E) (hx : x∈upper) := (hP.differentiableOn (by norm_num) x hx).hasFDerivWithinAt
  apply (contDiff_succ_iff_hasFDerivAt (n:=1)).2
  refine ⟨combine P (gradLo P),?_,combine_deriv f (valueLo f) P (gradLo P) hd0 (derivative0 f P hd0) (agree0 f) (agree1 P)⟩
  exact contDiff_one_iff_hasFDerivAt.mpr ⟨combine Q (hessLo Q),combine_cont _ _ hQ (continuous2 Q hQ) (agree2 Q),
    combine_deriv _ _ Q (hessLo Q) hd1 (derivative1 P Q hd1) (agree1 P) (agree2 Q)⟩

private theorem continuous1 (P : E → V) (hP : ContinuousOn P upper) : ContinuousOn (gradLo P) lower := by
  let _ : ContinuousAdd V := ContinuousLinearMap.isTopologicalAddGroup.toContinuousAdd
  have hc (t:ℝ) (ht:t≤0) : ContinuousOn (fun x => pre t (P (normalScale t x))) lower :=
    (pre t).continuous.comp_continuousOn (hP.comp (normalScale t).continuous.continuousOn (maps_lower t ht))
  have hw := (((hc (-1) (by norm_num)).const_smul (6:ℝ)).add
    ((hc (-2) (by norm_num)).const_smul (-8:ℝ))).add ((hc (-3) (by norm_num)).const_smul (3:ℝ))
  apply hw.congr
  intro x hx
  ext v
  simp [gradLo]
  ring

/-- The same explicit formula also extends a one-sided C¹ profile. -/
theorem extend_contDiff_one {f : E → ℝ} (hf : ContDiffOn ℝ 1 f upper) : ContDiff ℝ 1 (extend f) := by
  let P := fderivWithin ℝ f upper
  have hP : ContinuousOn P upper := (hf.fderivWithin (m:=0) upper_unique (by norm_num)).continuousOn
  have hd0 (x:E) (hx : x∈upper) := (hf.differentiableOn (by norm_num) x hx).hasFDerivWithinAt
  exact contDiff_one_iff_hasFDerivAt.mpr ⟨combine P (gradLo P),combine_cont _ _ hP (continuous1 P hP) (agree1 P),
    combine_deriv f (valueLo f) P (gradLo P) hd0 (derivative0 f P hd0) (agree0 f) (agree1 P)⟩

open Metric
private theorem localize {m : ℕ} {f : E → ℝ} {c:E} {r R:ℝ} (hr:0≤r) (hR:r<R)
    (hf : ContDiffOn ℝ m f (upper ∩ ball c R)) :
    ∃ g : E → ℝ, ContDiffOn ℝ m g upper ∧ EqOn g f (upper ∩ closedBall c r) := by
  obtain ⟨_,_,cut⟩ := CompactFlatHessian.exists_concentric_second_order_cutoff
  obtain ⟨η,hη,_,hK,hone,_,_,_⟩ := cut c hr (show r<(r+R)/2 by linarith)
  let g := fun x => η x*f x
  refine ⟨g,?_,?_⟩
  · intro x hx
    by_cases hs : x∈tsupport η
    · have hb : x∈ball c R := mem_ball.mpr ((mem_closedBall.mp (hK hs)).trans_lt (by linarith))
      exact (hη.contDiffWithinAt.of_le (by simp)).mul
        ((contDiffWithinAt_inter (isOpen_ball.mem_nhds hb)).1 (hf x ⟨hx,hb⟩))
    · apply ContDiffAt.contDiffWithinAt (f:=g)
      apply (show ContDiffAt ℝ m (fun _ : E => (0:ℝ)) x from contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hs] with y hy
      simp [g,hy]
  · intro x hx
    simp only [g,(hone x hx.2).self_of_nhds,one_mul]

/-- A C² function on a one-sided open ball has a globally C² representative
agreeing on every smaller closed half-ball, including its flat face. -/
theorem exists_local_c2_extension {f : E → ℝ} {c:E} {r R:ℝ} (hr:0≤r) (hR:r<R)
    (hf : ContDiffOn ℝ 2 f (upper ∩ ball c R)) :
    ∃ g : E → ℝ, ContDiff ℝ 2 g ∧ EqOn g f (upper ∩ closedBall c r) := by
  obtain ⟨g,hg,hgf⟩ := localize (m:=2) hr hR hf
  exact ⟨extend g,extend_contDiff_two hg,fun x hx => (extend_upper g hx.1).trans (hgf hx)⟩

/-- A C¹ function on a one-sided open ball has a globally C¹ representative
agreeing on every smaller closed half-ball, including its flat face. -/
theorem exists_local_c1_extension {f : E → ℝ} {c:E} {r R:ℝ} (hr:0≤r) (hR:r<R)
    (hf : ContDiffOn ℝ 1 f (upper ∩ ball c R)) :
    ∃ g : E → ℝ, ContDiff ℝ 1 g ∧ EqOn g f (upper ∩ closedBall c r) := by
  obtain ⟨g,hg,hgf⟩ := localize (m:=1) hr hR hf
  exact ⟨extend g,extend_contDiff_one hg,fun x hx => (extend_upper g hx.1).trans (hgf hx)⟩

end JSPPenrose.FlatSeeley
