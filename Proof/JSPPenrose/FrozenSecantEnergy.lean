import JSPPenrose.EnergyDecayScale
import JSPPenrose.DyadicEnergyIteration
import JSPPenrose.LocalEllipticRestriction

/-! A small residual relative to a frozen symmetric matrix gives a
scale-invariant gradient energy contraction without differentiating
spatial coefficients or assuming a modulus for the load. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Campanato

theorem secant_correction {δ : ℝ} (hd : 0 ≤ δ) (v w : SpatialPoint)
    (small : ‖w‖ ≤ δ * ‖v‖) :
    ∃ E : SpatialPoint →L[ℝ] SpatialPoint, E v = w ∧ ‖E‖ ≤ δ := by
  by_cases z : v = 0
  · rw [z,norm_zero,mul_zero] at small
    exact ⟨0, (norm_le_zero_iff.mp small).symm, by simpa only [norm_zero] using hd⟩
  have vp := norm_pos_iff.mpr z
  let E := (‖v‖^2)⁻¹ • (innerSL ℝ v).smulRight w
  refine ⟨E,?_,?_⟩
  · simp only [E,smul_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
      real_inner_self_eq_norm_sq,inv_smul_smul₀ (pow_ne_zero 2 vp.ne')]
  · dsimp only [E]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (‖v‖ ^ 2)⁻¹),
      ContinuousLinearMap.norm_smulRight_apply,innerSL_apply_norm,inv_mul_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left small vp.le).trans_eq (by ring)

theorem frozen_secant (A : SpatialPoint →L[ℝ] SpatialPoint) {δ : ℝ} (hd : 0 ≤ δ)
    (μ : Measure SpatialPoint) (v y : SpatialPoint → SpatialPoint)
    (close : ∀ᵐ x ∂μ, ‖y x - A (v x)‖ ≤ δ * ‖v x‖) :
    ∃ B : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint,
      (∀ᵐ x ∂μ, ‖A - B x‖ ≤ δ) ∧ (∀ᵐ x ∂μ, B x (v x) = y x) := by
  classical
  have pick (x : SpatialPoint) :
      ∃ E : SpatialPoint →L[ℝ] SpatialPoint, ‖A-E‖ ≤ δ ∧
        (‖y x - A (v x)‖ ≤ δ * ‖v x‖ → E (v x) = y x) := by
    by_cases h : ‖y x - A (v x)‖ ≤ δ * ‖v x‖
    · obtain ⟨F,hf,b⟩ := secant_correction hd _ _ h
      refine ⟨A+F,by simpa only [sub_add_cancel_left,norm_neg] using b,fun _ => ?_⟩
      rw [add_apply,hf,add_sub_cancel]
    exact ⟨A,by simpa only [sub_self,norm_zero] using hd,fun a => (h a).elim⟩
  choose B bd acts using pick
  exact ⟨B,Eventually.of_forall bd,close.mono acts⟩

theorem deviation_zero_integral (μ : Measure SpatialPoint) (f : SpatialPoint → SpatialPoint) :
    deviationEnergy μ f 0 = ∫ x, ‖f x‖^2 ∂μ := by simp only [deviationEnergy,sub_zero]

theorem norm_graph_energy (μ : Measure SpatialPoint) (f : Lp SpatialPoint 2 μ) :
    ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem volume_energy_ball (p : SpatialPoint) {r : ℝ} (hr : 0 < r) :
    volume.real (ball p r) = r ^ 3 * (Real.pi * 4 / 3) := by
  rw [measureReal_def,EuclideanSpace.volume_ball_fin_three,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le,ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]

end JSPPenrose.CompactFlatHessian
