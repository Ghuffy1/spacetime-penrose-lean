import JSPPenrose.NormalizeFlux

/-! Transport through a field of linear maps converging to the identity preserves the limiting flux of a vector of order inverse radius squared. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Normalization
open SmoothFlow Develop ContinuousLinearMap Twist Mean RestCorrection
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 150000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
local notation "𝓕" => cocompact SpatialPoint
variable {x y z p v : E} {L t r c : ℝ}


variable {V W : E → E} {T : E → Develop.Lin E}

structure Profile (V : E → E) (c : ℝ) : Prop where
  tail : ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓕, ‖z‖^2 * ‖V z‖ ≤ C
  value : Tendsto (surface V) 𝓕 (𝓝 c)

lemma radial_bound (z v : E) : |‖z‖ * ⟪z,v⟫| ≤ ‖z‖^2 * ‖v‖ := by
  rw [abs_mul,abs_norm,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (norm_nonneg _)

lemma negligible (h : Tendsto (fun z => ‖z‖^2 * ‖V z‖) 𝓕 (𝓝 0)) :
    Tendsto (surface V) 𝓕 (𝓝 0) :=
  squeeze_zero_norm' (Eventually.of_forall fun z => radial_bound z _) h

lemma Profile.transport (H : Profile V c) (ht : Tendsto T 𝓕 (𝓝 (ContinuousLinearMap.id ℝ E))) :
    Tendsto (surface (fun z => T z (V z))) 𝓕 (𝓝 c) := by
  obtain ⟨C,hC,h⟩ := H.tail
  have hh := (ht.sub_const (ContinuousLinearMap.id ℝ E)).norm.mul_const C
  rw [sub_self,norm_zero,zero_mul] at hh
  have he : Tendsto (fun z => surface (fun y => T y (V y)) z - surface V z) 𝓕 (𝓝 0) := by
    apply squeeze_zero_norm' _ hh
    filter_upwards [h] with z hz
    let S := T z - ContinuousLinearMap.id ℝ E
    rw [surface,surface,← mul_sub,← inner_sub_right,Real.norm_eq_abs]
    change |‖z‖ * ⟪z,S (V z)⟫| ≤ ‖S‖ * C
    refine (radial_bound _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (S.le_opNorm _) (sq_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  simpa only [sub_add_cancel,zero_add] using he.add H.value

lemma Profile.flux (H : Profile V c) (ht : Tendsto T 𝓕 (𝓝 (ContinuousLinearMap.id ℝ E)))
    (hf : ∀ᶠ z in 𝓕, ContinuousAt T z) (hv : ∀ᶠ z in 𝓕, ContinuousAt V z) :
    Tendsto (Normalization.flux (fun z => T z (V z))) atTop (𝓝 (4 * Real.pi * c)) := by
  apply flux_limit _ (H.transport ht)
  filter_upwards [hf,hv] with z hz hw using hz.clm_apply hw

lemma force_scale (hz : 3 < ‖z‖) :
    ‖z‖ ^ 2 * ‖Mean.force 1 z‖ = 1 := by
  have hp : 0 < ‖z‖ := by linarith
  rw [Mean.force,one_smul,norm_smul,RestCorrection.weight,coulomb_value hz.le,
    Real.norm_of_nonneg (by positivity)]
  field_simp

lemma force_value (hz : 3 < ‖z‖) : ‖z‖ * ⟪z,Mean.force 1 z⟫ = 1 := by
  have hp : 0 < ‖z‖ := by linarith
  rw [Mean.force,one_smul,real_inner_smul_right,real_inner_self_eq_norm_sq,
    RestCorrection.weight,coulomb_value hz.le]
  field_simp

end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
