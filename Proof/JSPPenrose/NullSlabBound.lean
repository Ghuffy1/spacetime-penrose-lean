import JSPPenrose.NullSlabIntegrable
import JSPPenrose.NullSlabTest

/-! Uniform derivative estimates for the longitudinal and transverse directions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace NullEnd.Slab
open Asymptotics Module Bornology RestCorrection
open scoped RealInnerProductSpace
local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "𝓕" => cocompact SpatialPoint
local notation "D" => fderiv ℝ
variable {a b c w x y : E} {f g h : E → ℝ} {s t C : ℝ}
    {B : OrthonormalBasis I ℝ E}

def Scale (B : OrthonormalBasis I ℝ E) (a : E) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ t : ℝ, 1 ≤ t → ‖stretch (B 0) t a‖ ≤ t ^ (-(4*s+1))

lemma normal (B : OrthonormalBasis I ℝ E) : Scale B (B 0) 0 := by
  refine ⟨le_rfl,fun t ht => ?_⟩
  rw [stretch_normal (B.norm_eq_one _),norm_smul,B.norm_eq_one,mul_one,
    Real.norm_of_nonneg (by positivity),mul_zero,zero_add,Real.rpow_neg (by positivity),Real.rpow_one]

lemma horizontal (B : OrthonormalBasis I ℝ E) {i : I} (hi : i ≠ 0) : Scale B (B i) (3/4) := by
  refine ⟨by norm_num,fun t ht => ?_⟩
  have ho : ⟪B 0,B i⟫ = 0 := B.orthonormal.inner_eq_zero hi.symm
  rw [stretch_horizontal ho,norm_smul,B.norm_eq_one,mul_one,
    Real.norm_of_nonneg (by positivity),Real.rpow_neg (by positivity),
    show (4:ℝ)*(3/4)+1 = (↑(4:ℕ) : ℝ) by norm_num,Real.rpow_natCast]

lemma support_decay (B : OrthonormalBasis I ℝ E) (hs : 0 ≤ s) (ht : 1 ≤ t)
    (hx : ‖stretch (B 0) t x‖ ≤ 3) :
    t ^ (-(4*s+1)) ≤ ((4:ℝ)^s * 4) * weight B s x := by
  have hp : 0 < t := by linarith
  have hH : 1 + ‖⟪B 0,x⟫‖ ≤ 4*t := by
    have h := (stretch_height (B.norm_eq_one 0) hp x).trans
      (mul_le_mul_of_nonneg_left hx hp.le)
    linarith
  have hR : 1 + ‖x‖ ≤ 4*t^4 := by
    have h := (stretch_size (B 0) ht x).trans (mul_le_mul_of_nonneg_left hx (by positivity))
    linarith [one_le_pow₀ ht (n:=4)]
  have ha := Real.rpow_le_rpow (by positivity) hR hs
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul hp.le] at ha
  norm_num only [Nat.cast_ofNat] at ha
  rw [weight,Real.rpow_neg hp.le,Real.rpow_add_one hp.ne',Real.rpow_neg (by positivity)]
  have hb := mul_le_mul ha hH (by positivity) (by positivity)
  field_simp
  linarith only [hb]

lemma Scale.bound (ha : Scale B a s) : ∃ K > (0:ℝ), ∀ t : ℝ, 1 ≤ t → ∀ x : E,
    ‖D (test (B 0) t) x a‖ ≤ K * weight B s x := by
  obtain ⟨K,hK,h⟩ := cut_norm
  refine ⟨K * (4^s * 4),by positivity,fun t ht x => ?_⟩
  by_cases hn : D (test (B 0) t) x a = 0
  · rw [hn,norm_zero]
    exact mul_nonneg (by positivity) (weight_pos _ _ _).le
  obtain ⟨hx,hf⟩ := h _ _ _ _ hn
  rw [mul_assoc K]
  exact hf.trans (mul_le_mul_of_nonneg_left ((ha.2 t ht).trans (support_decay B ha.1 ht hx)) hK.le)

end NullEnd.Slab

end JSPPenrose.FixedProfileJet.ExhaustionData
