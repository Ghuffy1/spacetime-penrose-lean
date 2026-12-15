import JSPPenrose.SupportProjectedHessian

/-! A noncritical supporting test has expansion at most that of the smooth surface that it supports. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {f φ : SpatialPoint → ℝ} {ψ : ℝ → ℝ} {x : SpatialPoint}
  {g A : TensorField} {s τ : ℝ}

theorem SupportsBelow.expansion (h : SupportsBelow φ f x) (hf : ContDiffAt ℝ 2 f x)
    (hφ : ContDiffAt ℝ 2 φ x) (hreg : grad f x ≠ 0) (hreg' : grad φ x ≠ 0)
    (hg : (g x).PosDef) (K : TensorField) (s : ℝ) :
    levelTest g K s φ x ≤ levelTest g K s f x := by
  obtain ⟨a,ha,he⟩ := h.multiplier (hf.differentiableAt (by norm_num))
    (hφ.differentiableAt (by norm_num)) hreg hreg'
  have hd : grad φ x = a • grad f x := funext fun i => he (spatialDirection i)
  have hp := covSquare_pos hg.inv hreg
  have hh := h.projected hf hφ hreg ha he hg.inv g
  dsimp only at hh
  unfold levelTest tangentialValue
  rw [hd,projection_rescale ha hp,covSquare_scale,add_zero,add_zero,Real.sqrt_mul (sq_nonneg a),
    Real.sqrt_sq ha.le]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_left hh
    (inv_nonneg.mpr (mul_nonneg ha.le (Real.sqrt_nonneg _)))).trans_eq ?_
  rw [← mul_assoc,_root_.mul_inv_rev,mul_assoc _ a⁻¹ a,inv_mul_cancel₀ ha.ne',mul_one]

end JSPPenrose.FixedProfileJet.Exterior
