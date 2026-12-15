import JSPPenrose.TransitionFamily

/-! Decay on the original end gives simultaneous smallness of the metric, radial-weighted tensor and metric derivatives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative


variable {g k : TensorField} {r : ℝ}

theorem ExteriorConstraints.small (h : ExteriorConstraints g k r) {ε : ℝ} (he : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ ∀ x : E, s < ‖x‖ → ‖g x - 1‖ ≤ ε ∧
      ∀ i j, ‖x‖ * |k x i j| ≤ ε ∧ ∀ a, ‖x‖ * |∂ₑ a (fun z => g z i j) x| ≤ ε := by
  obtain ⟨σ,ha,hg,hk⟩ := h.decay
  have hd := tendsto_rpow_neg_atTop (show 0 < σ by linarith)
  obtain ⟨C,_,s,_,hc⟩ := (tensorDecay_iff_coordinatePartial (by decide : 2 ≤ 2) σ
    (fun z => g z - 1) r (fun x hx => ((h.smooth _ hx).sub contDiffAt_const).of_le
      (by simp))).mp hg
  obtain ⟨D,_,u,_,hd'⟩ := (tensorDecay_iff_coordinatePartial (by decide : 1 ≤ 2) (σ+1)
    k r (fun x hx => (h.smoothK _ hx).of_le (by simp))).mp hk
  have hf : ∀ᶠ v : ℝ in atTop, 0 < v ∧ s < v ∧ u < v ∧
      C * v^(-σ) < ε ∧ D * v^(-σ) < ε :=
    (eventually_gt_atTop _).and ((eventually_gt_atTop _).and ((eventually_gt_atTop _).and
      (((hd.const_mul C).eventually (gt_mem_nhds (by simpa using he : C*0 < ε))).and
        ((hd.const_mul D).eventually (gt_mem_nhds (by simpa using he : D*0 < ε))))))
  obtain ⟨v,hv⟩ := eventually_atTop.1 hf
  refine ⟨v,(hv _ le_rfl).1,fun x hx => ?_⟩
  obtain ⟨hp,hs,hu,hC,hD⟩ := hv _ hx.le
  have scale (w : ℝ) : ‖x‖ * (w * ‖x‖ ^ (-(σ+1))) = w * ‖x‖ ^ (-σ) := by
    rw [show -(σ+1) = -σ-1 by ring,Real.rpow_sub hp,Real.rpow_one]
    field_simp
  constructor
  · apply (Matrix.norm_le_iff he.le).mpr
    intro i j
    have ht := hc 0 (by decide) x hs ![] i j
    simp only [Nat.cast_zero,add_zero,coordinatePartial] at ht
    exact ht.trans hC.le
  intro i j
  constructor
  · have ht := hd' 0 (by decide) x hu ![] i j
    simp only [Nat.cast_zero,add_zero,coordinatePartial] at ht
    exact (mul_le_mul_of_nonneg_left ht hp.le).trans ((scale D).trans_le hD.le)
  intro a
  have ht := hc 1 (by decide) x hs ![a] i j
  simp only [Nat.cast_one,coordinatePartial,Matrix.cons_val_zero,Matrix.sub_apply,
    partialDerivative,fderiv_sub_const] at ht
  exact (mul_le_mul_of_nonneg_left ht hp.le).trans ((scale C).trans_le hC.le)

end JSPPenrose.RestCorrection
