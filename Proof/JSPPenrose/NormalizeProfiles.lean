import JSPPenrose.NormalizeTransport

/-! Radial evaluation of the energy and trace-reversed momentum profiles. The extra angular terms cancel identically in the radial contraction. -/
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

def stress (p b v : E) := ⟪p,v⟫ • b + ⟪b,v⟫ • p - ⟪b,p⟫ • v

def momentumField (p : E) (V : E → E) (z : E) :=
  stress p (Mean.force 1 z) (V z)

def energyField (u : E → ℝ) (z : E) := u z • Mean.force 1 z

lemma stress_norm (p b v : E) :
    ‖stress p b v‖ ≤ 3 * ‖p‖ * ‖v‖ * ‖b‖ := by
  unfold stress
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_smul,norm_smul,norm_smul]
  linarith only [mul_le_mul_of_nonneg_right (norm_inner_le_norm p v (𝕜 := ℝ)) (norm_nonneg b),
    mul_le_mul_of_nonneg_right (norm_inner_le_norm b v (𝕜 := ℝ)) (norm_nonneg p),
    mul_le_mul_of_nonneg_right (norm_inner_le_norm b p (𝕜 := ℝ)) (norm_nonneg v)]

lemma radial_stress (p v z : E) :
    ⟪z,stress p (Mean.force 1 z) v⟫ = ⟪p,v⟫ * ⟪z,Mean.force 1 z⟫ := by
  simp only [stress,inner_sub_right,inner_add_right,real_inner_smul_right,Mean.force,
    one_smul,real_inner_smul_left]
  ring

lemma momentum_profile (p : E) (h : Tendsto V 𝓕 (𝓝 v)) :
    Profile (momentumField p V) ⟪p,v⟫ := by
  have hh : ∀ᶠ z in 𝓕, 3 < ‖z‖ := tendsto_norm_cocompact_atTop.eventually_gt_atTop _
  constructor
  · refine ⟨3 * ‖p‖ * (‖v‖+1) + 1,by positivity,?_⟩
    filter_upwards [hh,h.norm.eventually_le_const (lt_add_one _)] with z hz hv
    refine (mul_le_mul_of_nonneg_left (stress_norm _ _ _) (sq_nonneg _)).trans ?_
    rw [mul_left_comm _ (3 * ‖p‖ * ‖V z‖),force_scale hz,mul_one]
    exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans (le_add_of_nonneg_right one_pos.le)
  apply ((tendsto_const_nhds (x := p)).inner h (𝕜 := ℝ)).congr'
  filter_upwards [hh] with z hz
  rw [surface,momentumField,radial_stress,mul_left_comm,force_value hz,mul_one]

lemma energy_profile {u : E → ℝ} (h : Tendsto u 𝓕 (𝓝 t)) :
    Profile (energyField u) t := by
  have hh : ∀ᶠ z in 𝓕, 3 < ‖z‖ := tendsto_norm_cocompact_atTop.eventually_gt_atTop _
  constructor
  · refine ⟨‖t‖+1,by positivity,?_⟩
    filter_upwards [hh,h.norm.eventually_le_const (lt_add_one _)] with z hz hu
    rw [energyField,norm_smul,mul_left_comm,force_scale hz,mul_one]
    exact hu
  apply h.congr'
  filter_upwards [hh] with z hz
  rw [surface,energyField,real_inner_smul_right,mul_left_comm,force_value hz,mul_one]

end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
