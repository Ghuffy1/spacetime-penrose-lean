import JSPPenrose.OriginalCharges

/-! Compressing an expanding slab to a fixed cutoff ball. -/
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

def stretch (w : E) (t : ℝ) : E →L[ℝ] E :=
  (t^4)⁻¹ • ContinuousLinearMap.id ℝ E + (t⁻¹ - (t^4)⁻¹) • (innerSL ℝ w).smulRight w

lemma stretch_apply (w : E) (t : ℝ) (x : E) :
    stretch w t x = (t^4)⁻¹ • x + (t⁻¹ - (t^4)⁻¹) • (⟪w,x⟫ • w) := rfl

lemma stretch_normal (hw : ‖w‖ = 1) (t : ℝ) :
    stretch w t w = t⁻¹ • w := by
  rw [stretch_apply,real_inner_self_eq_norm_sq,hw,one_pow,one_smul,← add_smul]
  congr 1
  ring

lemma stretch_horizontal (ha : ⟪w,a⟫ = 0) (t : ℝ) :
    stretch w t a = (t^4)⁻¹ • a := by
  rw [stretch_apply,ha,zero_smul,smul_zero,add_zero]

lemma stretch_height (hw : ‖w‖ = 1) (ht : 0 < t) (x : E) :
    ‖⟪w,x⟫‖ ≤ t * ‖stretch w t x‖ := by
  have he : ⟪w,x⟫ = t * ⟪w,stretch w t x⟫ := by
    rw [stretch_apply,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,hw]
    field_simp
    ring
  conv_lhs => rw [he,norm_mul,Real.norm_of_nonneg ht.le]
  apply mul_le_mul_of_nonneg_left _ ht.le
  simpa only [hw,one_mul] using (show ‖⟪w,stretch w t x⟫‖ ≤ ‖w‖ * ‖stretch w t x‖ from
    norm_inner_le_norm _ _)

lemma stretch_size (w : E) (ht : 1 ≤ t) (x : E) :
    ‖x‖ ≤ t^4 * ‖stretch w t x‖ := by
  have hp : 0 < t := by linarith
  have he : 0 ≤ t⁻¹ - (t^4)⁻¹ :=
    sub_nonneg.mpr (inv_anti₀ hp (le_self_pow₀ ht (by norm_num : (4:ℕ) ≠ 0)))
  by_cases hx : x = 0
  · subst x
    rw [norm_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  have hu : (t^4)⁻¹ * (‖x‖ * ‖x‖) ≤ ⟪stretch w t x,x⟫ := by
    rw [stretch_apply,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_smul_left,real_inner_self_eq_norm_sq,sq]
    exact le_add_of_nonneg_right (mul_nonneg he (mul_self_nonneg _))
  rw [mul_assoc (t^4),← div_le_iff₀' (by positivity : 0 < t^4),div_eq_inv_mul]
  exact hu.trans (real_inner_le_norm _ _)

lemma stretch_limit (w x : E) : Tendsto (fun t => stretch w t x) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => (t^4)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by norm_num : (4:ℕ) ≠ 0)).inv_tendsto_atTop
  simp_rw [stretch_apply]
  simpa using (h.smul (tendsto_const_nhds (x:=x))).add
    ((tendsto_inv_atTop_zero.sub h).smul (tendsto_const_nhds (x:=⟪w,x⟫ • w)))

end NullEnd.Slab

end JSPPenrose.FixedProfileJet.ExhaustionData
