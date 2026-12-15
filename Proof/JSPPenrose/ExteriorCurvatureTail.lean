import JSPPenrose.ExteriorCurvatureError

/-! Supercritical powers for the difference of fluxes and the quadratic term on a first-order end. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open MeasureTheory Bornology

variable {g : TensorField} {q a : ℝ}

theorem FirstOrderEnd.quadratic_powers (h : FirstOrderEnd g q a) :
    ∃ R ≥ max a 1, ∃ C > (0:ℝ), ∀ x : SpatialPoint, R < ‖x‖ →
      ‖scalarCurvatureQuadraticRemainder g x‖ ≤ C * ‖x‖ ^ (-(2 * (q+1))) ∧
      ‖scalarCurvatureFluxIntegrand g x - energyFluxIntegrand g x‖ ≤
        C * ‖x‖ ^ (-(2*q+1)) := by
  obtain ⟨K,hK,hinv⟩ := mem_cocompact.mp h.uniform_inverse
  obtain ⟨s,_,hs⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨c,hc,r,hr,hb⟩ := h.decay
  let R := max (max a 1) (max r s)
  let A := 378 * (36 * c)^2
  let B := 3 * (243 * (3 * 2 * c) * c)
  refine ⟨R,le_max_left _ _,max A B,lt_max_of_lt_left (by unfold A; positivity),?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hx
  obtain ⟨h₃,h₄⟩ := max_lt_iff.mp h₂
  have hax := (max_lt_iff.mp h₁).1
  have hx₀ := h.radius.trans hax
  have hi : ‖(g x)⁻¹‖ ≤ 2 := le_of_lt (hinv (show x ∉ K from fun h => (hs x h).not_gt h₄))
  have hv : ‖g x - 1‖ ≤ c * ‖x‖ ^ (-q) := by
    simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero] using hb 0 (by norm_num) x h₃
  have hd : ‖fderiv ℝ g x‖ ≤ c * ‖x‖ ^ (-(q+1)) := by
    simpa only [norm_iteratedFDeriv_one,fderiv_sub_const,Nat.cast_one] using hb 1 le_rfl x h₃
  constructor
  · calc
      _ ≤ 378 * (36 * ‖fderiv ℝ g x‖)^2 := h.remainder_bound hax hi
      _ ≤ 378 * (36 * (c * ‖x‖ ^ (-(q+1))))^2 := by gcongr
      _ = A * ‖x‖ ^ (-(2 * (q+1))) := by
        rw [show -(2 * (q+1)) = -(q+1) + -(q+1) by ring,Real.rpow_add hx₀]
        unfold A
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  calc
    _ ≤ 3 * (243 * (3 * 2 * ‖g x-1‖) * ‖fderiv ℝ g x‖) := h.flux_bound hax hi
    _ ≤ 3 * (243 * (3 * 2 * (c * ‖x‖ ^ (-q))) * (c * ‖x‖ ^ (-(q+1)))) := by gcongr
    _ = B * ‖x‖ ^ (-(2*q+1)) := by
      rw [show -(2*q+1) = -q + -(q+1) by ring,Real.rpow_add hx₀]
      unfold B
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem FirstOrderEnd.remainder_integrable (h : FirstOrderEnd g q a) :
    ∃ R ≥ a, IntegrableOn (scalarCurvatureQuadraticRemainder g) {x | R < ‖x‖} := by
  obtain ⟨R,hR,C,hC,hb⟩ := h.quadratic_powers
  obtain ⟨ha,h₁⟩ := max_le_iff.mp hR
  have hc : ContinuousOn (scalarCurvatureQuadraticRemainder g) {x | R < ‖x‖} :=
    fun x hx => (contDiffAt_scalarCurvatureQuadraticRemainder (h.smooth x (ha.trans_lt hx))
      (h.invertible x (ha.trans_lt hx))).continuousAt.continuousWithinAt
  exact ⟨R,ha,integrableOn_of_power_decay h₁ (by linarith [h.rate] : 3 < 2*(q+1)) hC.le
    (hc.aestronglyMeasurable (isOpen_lt continuous_const continuous_norm).measurableSet)
    (fun x hx => (hb x hx).1)⟩

end JSPPenrose.FixedProfileJet.Exterior
