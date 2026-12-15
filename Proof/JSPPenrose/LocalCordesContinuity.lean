import JSPPenrose.JointCordesEnergy

/-! A strict defect at one point yields a common smaller ball and a neighborhood of parameters. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

variable {I : Type*} [TopologicalSpace I] [FirstCountableTopology I]

def principalDefect (T : CovariantTensor) : ℝ :=
  ∑ k : SpatialIndex, ∑ l : SpatialIndex, (T k l - (1 : CovariantTensor) k l)^2

omit [FirstCountableTopology I] in
theorem defect_neighborhood (i : I) (p : SpatialPoint) (R : ℝ) (hR : 0 < R)
    (a : I → TensorField)
    (coeff : ∀ k l, ContinuousOn (fun z : I × SpatialPoint => a z.1 z.2 k l)
      (univ ×ˢ closedBall p R))
    (defect : principalDefect (a i p) < 1) :
    ∃ S ∈ 𝓝 i, ∃ t > (0:ℝ), closedBall p t ⊆ closedBall p R ∧
      ∃ d ≥ (0:ℝ), d < 1 ∧ ∀ j ∈ S, ∀ x ∈ closedBall p t, principalDefect (a j x) ≤ d^2 := by
  let D := closedBall p R
  let b (z : I × SpatialPoint) := principalDefect (a z.1 z.2)
  have hc : ContinuousOn b (univ ×ˢ D) := by
    unfold b principalDefect
    apply continuousOn_finsetSum
    intro k _
    apply continuousOn_finsetSum
    intro l _
    exact ((coeff k l).sub continuousOn_const).pow 2
  have hi : ContinuousAt b (i,p) :=
    hc.continuousAt (prod_mem_nhds univ_mem (closedBall_mem_nhds p hR))
  have nn : 0 ≤ b (i,p) := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨v,hv,v1⟩ := exists_between defect
  have hv' : 0 < v := nn.trans_lt hv
  let d := Real.sqrt v
  have hd : 0 < d := Real.sqrt_pos.mpr hv'
  have hd1 : d < 1 := by simpa using Real.sqrt_lt_sqrt hv'.le v1
  have small : {z | b z < v} ∈ 𝓝 (i,p) := hi.tendsto (gt_mem_nhds hv)
  obtain ⟨S,hS,T,hT,inside⟩ := mem_nhds_prod_iff.mp small
  obtain ⟨t,ht,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hT (ball_mem_nhds p hR))
  refine ⟨S,hS,t,ht,fun x hx => ball_subset_closedBall (sub hx).2,d,hd.le,hd1,?_⟩
  intro j hj x hx
  have h : b (j,x) < v := inside (show (j,x) ∈ S ×ˢ T from ⟨hj,(sub hx).1⟩)
  exact h.le.trans_eq (Real.sq_sqrt hv'.le).symm

theorem local_cordes_continuity (i : I) (p : SpatialPoint) (R : ℝ) (hR : 0 < R)
    (u : I → SpatialPoint → ℝ) (a : I → TensorField)
    (reg : ∀ j x, x ∈ closedBall p R → ContDiffAt ℝ 2 (u j) x)
    (val : ContinuousOn (Function.uncurry u) (univ ×ˢ closedBall p R))
    (grad : ∀ k : SpatialIndex, ContinuousOn (fun z : I × SpatialPoint => gradient (u z.1) z.2 k)
      (univ ×ˢ closedBall p R))
    (coeff : ∀ k l, ContinuousOn (fun z : I × SpatialPoint => a z.1 z.2 k l)
      (univ ×ˢ closedBall p R))
    (eq : ContinuousOn (fun z : I × SpatialPoint =>
      weakPrincipalValue (a z.1) (classicalSecond (u z.1)) z.2) (univ ×ˢ closedBall p R))
    (defect : principalDefect (a i p) < 1) :
    ∃ r > (0:ℝ), r < R ∧ Tendsto (fun j => ∫ x in ball p r,
      weakHessianSquare (fun k l y => classicalSecond (u j) k l y - classicalSecond (u i) k l y) x)
        (𝓝 i) (𝓝 0) := by
  obtain ⟨S,hS,t,ht,sub,d,hd,hd1,bound⟩ := defect_neighborhood i p R hR a coeff defect
  let D := closedBall p R
  let r := min (t/2) (R/2)
  have hr : 0 < r := lt_min (half_pos ht) (half_pos hR)
  have rt : r < t := (min_le_left _ _).trans_lt (half_lt_self ht)
  refine ⟨r,hr,(min_le_right _ _).trans_lt (half_lt_self hR),?_⟩
  let i' : S := ⟨i,mem_of_mem_nhds hS⟩
  let P (z : S × SpatialPoint) : I × SpatialPoint := (z.1.val,z.2)
  have hP : Continuous P := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hm : MapsTo P (univ ×ˢ closedBall p t) (univ ×ˢ D) :=
    fun z hz => ⟨mem_univ _,sub hz.2⟩
  rw [← (nhdsWithin_eq_nhds.mpr hS)]
  rw [nhdsWithin_eq_map_subtype_coe (mem_of_mem_nhds hS), tendsto_map'_iff]
  refine joint_cordes_energy i' p r t d hr.le rt hd hd1
    (fun j => u j.val) (fun j => a j.val)
    (fun j x hx => reg j.val x (sub hx)) ?_ ?_ ?_ ?_ (fun j => bound j.val j.property)
  · change ContinuousOn (fun z : S × SpatialPoint => u z.1.val z.2) (univ ×ˢ closedBall p t)
    simpa only [Function.comp_def,Function.uncurry,P] using val.comp hP.continuousOn hm
  · intro k
    simpa only [Function.comp_def,P] using (grad k).comp hP.continuousOn hm
  · intro k l
    simpa only [Function.comp_def,P] using (coeff k l).comp hP.continuousOn hm
  · simpa only [Function.comp_def,P] using eq.comp hP.continuousOn hm

end JSPPenrose.CompactFlatHessian
