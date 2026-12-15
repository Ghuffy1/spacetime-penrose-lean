import JSPPenrose.ExteriorOffset
import JSPPenrose.ExteriorSlopeProfile

/-! Two-point comparison on an ordinary ball where the coefficient oscillation is small in scale. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {A : TensorField} {p : SpatialPoint} {R b F : ℝ} {u : SpatialPoint → ℝ}

structure SlopeBall (A : TensorField) (p : SpatialPoint) (R : ℝ) : Prop where
  pos : 0 < R
  close : ∀ x ∈ closedBall p R, ∀ i j, |(A x-1) i j| ≤ 1/1000
  oscillation : ∀ x ∈ closedBall p R, ∀ y ∈ closedBall p R, ∀ i j,
    |(A x-A y) i j| ≤ ‖x-y‖/(1000*R)

structure SlopeTest (A : TensorField) (p : SpatialPoint) (R b F : ℝ)
    (u : SpatialPoint → ℝ) : Prop where
  pos : 0 < b
  nonneg : 0 ≤ F
  smooth : ∀ x ∈ closedBall p R, ContDiffAt ℝ 2 u x
  size : ∀ x ∈ closedBall p R, |u x| ≤ b*R^2
  rhs : ∀ x ∈ closedBall p R, |L A u x| ≤ F

theorem SlopeBall.modulus (h : SlopeBall A p R) (t : SlopeTest A p R b F u)
    {v w : SpatialPoint} (hv : v ∈ closedBall p R) (hw : w ∈ closedBall p R) :
    offset u p (-(6*b)) v - offset u p (6*b) w ≤ slopeProfile (2000*(b+F)) R ‖v-w‖ := by
  have hR := h.pos
  have bp := t.pos
  have fp := t.nonneg
  let l := 2000*(b+F)
  have hl : 0 ≤ l := by unfold l; positivity
  let S := closedBall p R
  let f := offset u p (-(6*b))
  let g := offset u p (6*b)
  let Φ := fun a : SpatialPoint × SpatialPoint => f a.1 - g a.2 - slopeProfile l R ‖a.1-a.2‖
  have hc : ContinuousOn Φ (S ×ˢ S) := by
    intro a ha
    have hf : ContinuousAt f a.1 := (offset_smooth (t.smooth _ ha.1) p _).continuousAt
    have hg : ContinuousAt g a.2 := (offset_smooth (t.smooth _ ha.2) p _).continuousAt
    have hc' : Continuous (slopeProfile l R) := by unfold slopeProfile; fun_prop
    exact ((hf.comp continuous_fst.continuousAt).sub
      (hg.comp continuous_snd.continuousAt) |>.sub
      (hc'.comp (continuous_fst.sub continuous_snd).norm).continuousAt).continuousWithinAt
  by_contra! bad
  have hK := isCompact_closedBall p R
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hm⟩ := (hK.prod hK).exists_isMaxOn ⟨(v,w),hv,hw⟩ hc
  have big : 0 < Φ (x,y) := (show 0 < Φ (v,w) from sub_pos.mpr bad).trans_le (hm ⟨hv,hw⟩)
  have hu : ‖x-y‖ ≤ 2*R := by
    rw [← dist_eq_norm,two_mul]
    exact (dist_triangle x p y).trans (add_le_add (mem_closedBall.mp hx)
      (by rw [dist_comm]; exact mem_closedBall.mp hy))
  have hpos : 0 < f x - g y :=
    (slope_nonneg hl (norm_nonneg _) hu).trans_lt (sub_pos.mp big)
  simp only [f,g,offset_eq] at hpos
  have h₁ := (abs_le.mp (t.size x hx)).2
  have h₂ := (abs_le.mp (t.size y hy)).1
  have hn : x ≠ y := by
    intro hxy
    rw [hxy] at hpos
    linarith only [hpos,mul_nonneg bp.le (sq_nonneg ‖y-p‖)]
  have h₃ := mul_pos bp (sq_pos_of_pos hR)
  have ia : ‖x-p‖ < R := by
    refine (mem_closedBall_iff_norm.mp hx).lt_of_ne fun eq => ?_
    rw [eq] at hpos
    linarith only [hpos,h₁,h₂,h₃,mul_nonneg bp.le (sq_nonneg ‖y-p‖)]
  have ib : ‖y-p‖ < R := by
    refine (mem_closedBall_iff_norm.mp hy).lt_of_ne fun eq => ?_
    rw [eq] at hpos
    linarith only [hpos,h₁,h₂,h₃,mul_nonneg bp.le (sq_nonneg ‖x-p‖)]
  have hm' : IsLocalMax Φ (x,y) :=
    hm.isLocalMax (prod_mem_nhds (closedBall_mem_nhds_of_mem (mem_ball_iff_norm.mpr ia))
      (closedBall_mem_nhds_of_mem (mem_ball_iff_norm.mpr ib)))
  have ht := slope_trace hl hR hn hu (offset_smooth (t.smooth x hx) p (-(6*b)))
    (offset_smooth (t.smooth y hy) p (6*b)) (h.close x hx) (h.oscillation x hx y hy) hm'
  rw [contract_offset (t.smooth x hx),contract_offset (t.smooth y hy)] at ht
  unfold l at ht
  linarith only [ht,(abs_le.mp (t.rhs x hx)).1,(abs_le.mp (t.rhs y hy)).2,bp,fp,
    mul_le_mul_of_nonneg_left (near_trace (h.close x hx)) bp.le,
    mul_le_mul_of_nonneg_left (near_trace (h.close y hy)) bp.le]

end JSPPenrose.FixedProfileJet.Exterior
