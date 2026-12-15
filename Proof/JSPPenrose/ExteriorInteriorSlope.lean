import JSPPenrose.ExteriorSlopeBall

/-! A scale-explicit Lipschitz estimate at the center for nondivergence equations with a bounded right side. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {A : TensorField} {p : SpatialPoint} {R b F : ℝ} {u : SpatialPoint → ℝ}

theorem SlopeBall.center_bound (h : SlopeBall A p R) (t : SlopeTest A p R b F u)
    {x : SpatialPoint} (hx : x ∈ closedBall p R) :
    ‖u x - u p‖ ≤ 2010 * (b+F) * R * ‖x-p‖ := by
  have hR := h.pos
  have bp := t.pos
  have fp := t.nonneg
  have hp := mem_closedBall_self hR.le (x:=p)
  have h₁ := h.modulus t hx hp
  have h₂ := h.modulus t hp hx
  rw [norm_sub_rev p x] at h₂
  simp only [offset_eq,slopeProfile,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,mul_zero,add_zero] at h₁ h₂
  have hm := mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hx)
    (mul_nonneg bp.le (norm_nonneg (x-p)))
  have hn := mul_nonneg (add_nonneg bp.le fp) (sq_nonneg ‖x-p‖)
  have hb := mul_nonneg (mul_nonneg bp.le hR.le) (norm_nonneg (x-p))
  have hf := mul_nonneg (mul_nonneg fp hR.le) (norm_nonneg (x-p))
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · linarith only [h₂,hm,hn,hb,hf]
  · linarith only [h₁,hm,hn,hb,hf]

theorem SlopeBall.gradient (h : SlopeBall A p R) (t : SlopeTest A p R b F u) :
    ‖fderiv ℝ u p‖ ≤ 2010 * (b+F) * R := by
  have hR := h.pos
  have bp := t.pos
  have fp := t.nonneg
  refine ((t.smooth p (mem_closedBall_self hR.le)).differentiableAt
    (by norm_num)).hasFDerivAt.le_of_lip' (by positivity) ?_
  exact (eventually_mem_set.mpr (closedBall_mem_nhds p hR)).mono fun _ hx =>
    h.center_bound t hx

end JSPPenrose.FixedProfileJet.Exterior
