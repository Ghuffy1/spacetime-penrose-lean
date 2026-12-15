import JSPPenrose.OddResponseGraph
import JSPPenrose.ReflectedHolderFields

/-! Continuous coefficient limits keep the open-side ellipticity and Hölder constants up to the face. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open NeumannReflection ViscousJangReflection

theorem chart_entry_abs (A : CovariantTensor) (i j : SpatialIndex) :
    |A i j| ≤ ‖Elliptic.matrixCLM A‖ := by
  let v := EuclideanSpace.single j (1:ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  have hentry : (Elliptic.matrixCLM A v) i = A i j := by
    rw [Elliptic.matrixCLM_apply]
    simp [v,EuclideanSpace.single,PiLp.single_apply]
  rw [← hentry,← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans (((Elliptic.matrixCLM A).le_opNorm v).trans_eq (by rw [hv,mul_one]))

theorem closed_upper_in_closure {n : SpatialIndex} {r R : ℝ} (hr : r < R) :
    closedBall (0:SpatialPoint) r ∩ closedUpperHalfSpace n ⊆ closure (openUpperHalfBall n 0 R) := by
  intro x hx
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let t := min (ε/2) ((R-r)/2)
  have ht : 0 < t := by unfold t; exact lt_min (by linarith) (by linarith)
  have h1 : t ≤ ε/2 := min_le_left _ _
  have h2 : t ≤ (R-r)/2 := min_le_right _ _
  let y := x + EuclideanSpace.single n t
  have hd : dist x y = t := by
    rw [dist_comm,dist_eq_norm]
    simp [y,Real.norm_eq_abs,abs_of_pos ht]
  refine ⟨y,⟨?_,?_⟩,by linarith⟩
  · change dist y (0:SpatialPoint) < R
    have := mem_closedBall.mp hx.1
    linarith [dist_triangle y x 0,dist_comm x y]
  · have hx' : 0 ≤ x n := hx.2
    change 0 < y n
    simp only [y,PiLp.add_apply,EuclideanSpace.single,PiLp.single_apply,ite_true]
    exact add_pos_of_nonneg_of_pos hx' ht

theorem ChartMatrixBounds.transfer {U V : Set SpatialPoint} {A B : TensorField}
    {ell M : ℝ} {K α : ℝ≥0} (mat : ChartMatrixBounds U A ell M K α)
    (sub : V ⊆ U) (eq : EqOn B A V) : ChartMatrixBounds V B ell M K α := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx; rw [eq hx]; exact mat.entries x (sub hx)
  · intro x hx; rw [eq hx]; exact mat.coercive x (sub hx)
  · intro x hx; rw [eq hx]; exact mat.norm x (sub hx)
  · intro x hx; rw [eq hx]; exact mat.symmetric x (sub hx)
  · intro x hx y hy
    simp only [eq hx,eq hy]
    exact mat.holder x (sub hx) y (sub hy)

private theorem distance_continuous {E : Type*} [NormedAddCommGroup E]
    {f g : SpatialPoint → E} {U : Set SpatialPoint}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    ContinuousOn (fun x => dist (f x) (g x)) U := by
  simp only [dist_eq_norm]
  exact (hf.sub hg).norm

theorem ChartMatrixBounds.extend {U : Set SpatialPoint} {A : TensorField}
    {ell M : ℝ} {K α : ℝ≥0} (mat : ChartMatrixBounds U A ell M K α)
    (hc : ContinuousOn (fun x => Elliptic.matrixCLM (A x)) (closure U)) :
    ChartMatrixBounds (closure U) A ell M K α := by
  let P := fun x => Elliptic.matrixCLM (A x)
  have pn : ∀ x ∈ closure U, ‖P x‖ ≤ M :=
    fun _ hx => le_on_closure mat.norm hc.norm continuousOn_const hx
  have cc (v : SpatialPoint) : ContinuousOn (fun x => P x v) (closure U) :=
    hc.clm_apply continuousOn_const
  refine ⟨fun x hx i j => (chart_entry_abs _ i j).trans (pn x hx),?_,pn,?_,?_⟩
  · intro x hx v
    exact le_on_closure (fun y hy => mat.coercive y hy v) continuousOn_const
      ((cc v).inner continuousOn_const) hx
  · intro x hx v w
    apply le_antisymm
    · exact le_on_closure (fun y hy => (mat.symmetric y hy v w).le)
        ((cc v).inner continuousOn_const) (continuousOn_const.inner (cc w)) hx
    · exact le_on_closure (fun y hy => (mat.symmetric y hy v w).ge)
        (continuousOn_const.inner (cc w)) ((cc v).inner continuousOn_const) hx
  · intro x hx y hy
    have h1 (y : SpatialPoint) (hy : y ∈ U) : dist (P x) (P y) ≤ (K:ℝ) * dist x y ^ (α:ℝ) :=
      le_on_closure (fun _ hz => mat.holder.dist_le hz hy) (distance_continuous hc continuousOn_const)
        (continuousOn_const.mul ((distance_continuous continuousOn_id continuousOn_const).rpow_const
          (fun _ _ => Or.inr α.coe_nonneg))) hx
    have h2 : dist (P x) (P y) ≤ (K:ℝ) * dist x y ^ (α:ℝ) :=
      le_on_closure h1 (distance_continuous continuousOn_const hc)
        (continuousOn_const.mul ((distance_continuous continuousOn_const continuousOn_id).rpow_const
          (fun _ _ => Or.inr α.coe_nonneg))) hy
    rw [edist_dist,edist_dist,ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul K.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal h2

end JSPPenrose.CompactFlatHessian
