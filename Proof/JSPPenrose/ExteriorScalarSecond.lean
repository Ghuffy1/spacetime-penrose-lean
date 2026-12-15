import JSPPenrose.ExteriorTensorSecond
import JSPPenrose.DerivativeDecay

/-! Convert the three sharp bounds on a scalar field to the second-order Fréchet decay convention. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology

theorem directions_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : SpatialPoint →L[ℝ] E} {C : ℝ}
    (hc : 0 ≤ C) (h : ∀ i, ‖T (spatialDirection i)‖ ≤ C) : ‖T‖ ≤ 3*C := by
  refine T.opNorm_le_bound (by positivity) fun v => ?_
  conv_lhs => rw [decompose_direction v]
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hi (i : SpatialIndex) : ‖T (v i • spatialDirection i)‖ ≤ ‖v‖*C := by
    rw [map_smul,norm_smul]
    exact mul_le_mul (PiLp.norm_apply_le v _) (h i) (norm_nonneg _) (norm_nonneg _)
  refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ => hi i).trans_eq ?_
  simp [SpatialIndex]
  ring


theorem scalar_norm_second {f : SpatialPoint → ℝ} {y : SpatialPoint} {C : ℝ}
    (hf : ContDiffAt ℝ 2 f y) (hc : 0 ≤ C) (h : ∀ i j, |partialD i (partialD j f) y| ≤ C) :
    ‖iteratedFDeriv ℝ 2 f y‖ ≤ 3*(3*C) := by
  have hn : ‖iteratedFDeriv ℝ (1+1) f y‖ = ‖fderiv ℝ (fderiv ℝ f) y‖ := by
    rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one]
  rw [hn]
  apply directions_norm (by positivity)
  intro i
  apply directions_norm hc
  intro j
  have hd := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have hu := h i j
  unfold partialD at hu
  rw [fderiv_clm_apply hd (differentiableAt_const _)] at hu
  simpa [spatialDirection] using hu

theorem scalar_second {f : SpatialPoint → ℝ} {A B C : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (h : ∀ᶠ x in cocompact SpatialPoint, ContDiffAt ℝ 2 f x ∧ |f x| ≤ A * radial 1 x ∧
      (∀ i, |partialD i f x| ≤ B/‖x‖^2) ∧
      ∀ i j, |partialD i (partialD j f) x| ≤ C/‖x‖^3) :
    DerivativeDecay 2 1 f := by
  obtain ⟨K,hK,reg⟩ := mem_cocompact.mp h
  obtain ⟨R,hR,bd⟩ := hK.isBounded.exists_pos_norm_le
  let M := max A (max (3*B) (3*(3*C)))
  refine ⟨M,ha.trans_le (le_max_left _ _),R,hR,?_⟩
  intro n hn x hx
  obtain ⟨hf,h₀,h₁,h₂⟩ := reg (show x ∉ K from fun h' => (bd x h').not_gt hx)
  have hx₀ := hR.trans hx
  interval_cases n
  · rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Nat.cast_zero,add_zero]
    exact h₀.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (radial_pos 1 hx₀).le)
  · rw [norm_iteratedFDeriv_one,Nat.cast_one,one_add_one_eq_two,Real.rpow_neg hx₀.le,
      Real.rpow_two,← div_eq_mul_inv]
    refine (directions_norm (C:=B/‖x‖^2) (by positivity) (fun i => h₁ i)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  · rw [Nat.cast_ofNat,show (1:ℝ)+2=3 by norm_num,Real.rpow_neg hx₀.le,Real.rpow_ofNat,← div_eq_mul_inv]
    refine (scalar_norm_second hf (by positivity) h₂).trans ?_
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)

end JSPPenrose.FixedProfileJet.Exterior
