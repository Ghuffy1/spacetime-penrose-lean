import JSPPenrose.SpatialBoost

/-! Timelike parameters, the induced spatial norm and the angular correction. -/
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


variable (b : Boost)

theorem Boost.of_timelike (e : ℝ) (P : E) (ht : ‖P‖ < e) :
    ∃ u : Boost, u.m = invariantMass e ‖P‖ ∧ u.m * u.γ = e ∧ u.m • u.p = P := by
  let m := invariantMass e ‖P‖
  have he := lt_of_le_of_lt (norm_nonneg P) ht
  have hr : 0 < e^2 - ‖P‖^2 := sub_pos.mpr (by nlinarith [norm_nonneg P])
  have hm : 0 < m := Real.sqrt_pos.mpr hr
  have hm' : m^2 = e^2 - ‖P‖^2 := Real.sq_sqrt hr.le
  have hq : (e/m)^2 = 1 + ‖m⁻¹ • P‖^2 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hm).le]
    field_simp
    linarith
  refine ⟨⟨m,e/m,m⁻¹ • P,hm,div_pos he hm,hq⟩,rfl,?_,?_⟩
  · change m * (e/m) = e
    field_simp
  · exact smul_inv_smul₀ hm.ne' P

def Boost.time (b : Boost) (x : E) : ℝ := ⟪b.p,x⟫

theorem Boost.spatial_apply (x : E) :
    b.spatial x = x + (b.time x / (b.γ + 1)) • b.p := by
  rw [spatial,boostLinear_apply,time,div_eq_inv_mul]

theorem Boost.spatial_inner (x y : E) :
    ⟪b.spatial x,b.spatial y⟫ = ⟪x,y⟫ + b.time x * b.time y := by
  rw [b.spatial_apply,b.spatial_apply,inner_add_left,inner_add_right,inner_add_right,
    real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm b.p x]
  unfold time
  rw [show ‖b.p‖^2 = b.γ^2 - 1 by linarith [b.shell]]
  have h := b.future
  field_simp
  ring

theorem Boost.norm_square (x : E) : ‖b.spatial x‖ ^ 2 = ‖x‖^2 + b.time x ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq,sq] using b.spatial_inner x x

theorem Boost.expands (x : E) : ‖x‖ ≤ ‖b.spatial x‖ := by
  nlinarith [b.norm_square x,norm_nonneg (b.spatial x),sq_nonneg (b.time x)]

theorem Boost.time_spatial (x : E) : b.time (b.spatial x) = b.γ * b.time x := by
  rw [b.spatial_apply]
  unfold time
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    show ‖b.p‖^2 = b.γ^2 - 1 by linarith [b.shell]]
  have h := b.future
  field_simp
  ring

theorem Boost.spatial_symmetric (x y : E) : ⟪b.spatial x,y⟫ = ⟪x,b.spatial y⟫ := by
  rw [b.spatial_apply,b.spatial_apply,inner_add_left,real_inner_smul_left,
    inner_add_right,real_inner_smul_right,real_inner_comm b.p x]
  unfold time
  ring

end JSPPenrose.RestCorrection
