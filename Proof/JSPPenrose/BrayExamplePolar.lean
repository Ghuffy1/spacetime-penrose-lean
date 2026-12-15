import JSPPenrose.BrayExampleDirection
import JSPPenrose.SchwarzschildSignedHorizon

/-! The Schwarzschild spatial metric in isotropic coordinates equals
the polar metric written in lapse and angular variables. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "W" => EuclideanSpace ℝ (Fin 2)
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)


namespace Polar
open SchwarzschildGraph

def radial (z : V) := ‖z‖

def ratio (m t : ℝ) := (2*t-m)/(2*t+m)

def lapse (m : ℝ) := ratio m ∘ radial

variable {m : ℝ} {z : V}

theorem exterior_pos (hm : 0 < m) (hz : z ∈ exterior m) : 0 < ‖z‖ := by
  change m/2 < ‖z‖ at hz
  linarith

theorem lapse_pos (hm : 0 < m) (hz : z ∈ exterior m) : 0 < lapse m z := by
  change m/2 < ‖z‖ at hz
  exact div_pos (by show 0 < 2*‖z‖-m; linarith) (by show 0 < 2*‖z‖+m; linarith)

theorem lapse_lt (hm : 0 < m) (hz : z ∈ exterior m) : lapse m z ^ 2 < 1 := by
  have h : lapse m z < 1 := by
    exact (div_lt_one (by show 0 < 2*‖z‖+m; positivity)).mpr (by linarith)
  nlinarith only [h,lapse_pos hm hz]

theorem lapse_sq (hm : 0 < m) (hz : z ∈ exterior m) : lapseSq m z = lapse m z ^ 2 := by
  have hr := exterior_pos hm hz
  unfold lapseSq phi lapse ratio radial
  simp only [Function.comp_apply]
  congr 1
  field_simp

theorem ratio_deriv {t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    HasDerivAt (ratio m) (4*m/(2*t+m)^2) t := by
  have h := (hasDerivAt_id' t).const_mul 2
  convert (h.sub_const m).fun_div (h.add_const m) (by positivity) using 1 <;> first | rfl | ring

theorem radial_reg (hz : z ≠ 0) : DifferentiableAt ℝ radial z :=
  (contDiffAt_norm (n:=∞) ℝ hz).differentiableAt (by simp)

theorem lapse_reg (hm : 0 < m) (hz : z ∈ exterior m) : DifferentiableAt ℝ (lapse m) z :=
  (ratio_deriv hm (exterior_pos hm hz)).differentiableAt.comp z
    (radial_reg (norm_pos_iff.mp (exterior_pos hm hz)))

theorem lapse_rate (hm : 0 < m) (hz : z ∈ exterior m) (v : V) :
    fderiv ℝ (lapse m) z v = fderiv ℝ radial z v * (4*m/(2*‖z‖+m)^2) := by
  have hr := exterior_pos hm hz
  have h := (ratio_deriv hm hr).hasFDerivAt.comp z (radial_reg (norm_pos_iff.mp hr)).hasFDerivAt
  exact congrArg (fun L : V →L[ℝ] ℝ => L v) h.fderiv

theorem polar_square (hz : z ≠ 0) (v : V) :
    ‖v‖^2 = ‖z‖^2 * ‖fderiv ℝ direction z v‖^2 + (fderiv ℝ radial z v)^2 := by
  let D := fderiv ℝ direction z
  let L := fderiv ℝ radial z
  have hd : HasFDerivAt direction D z :=
    ((smooth_direction hz).differentiableAt (by simp)).hasFDerivAt
  have hr : HasFDerivAt radial L z := (radial_reg hz).hasFDerivAt
  have h₁ : (fun _ : V => (1:ℝ)) =ᶠ[𝓝 z] (fun y => ‖direction y‖^2) := by
    filter_upwards [eventually_ne_nhds hz] with y hy
    rw [direction_norm hy,one_pow]
  have h₂ : id =ᶠ[𝓝 z] radial • direction := by
    filter_upwards [eventually_ne_nhds hz] with y hy
    change y = ‖y‖ • ‖y‖⁻¹ • y
    exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr hy) y).symm
  have horth : ⟪direction z,D v⟫ = 0 := by
    have h := (hd.norm_sq.congr_of_eventuallyEq h₁).unique (hasFDerivAt_const (1:ℝ) z)
    rw [two_smul] at h
    have hv : ⟪direction z,D v⟫ + ⟪direction z,D v⟫ = 0 :=
      congrArg (fun f : V →L[ℝ] ℝ => f v) h
    linarith only [hv]
  have hsplit : ‖z‖ • D v + L v • direction z = v := by
    have h := ((hr.smul hd).congr_of_eventuallyEq h₂).unique (hasFDerivAt_id z)
    exact congrArg (fun f : V →L[ℝ] V => f v) h
  conv_lhs => rw [← hsplit]
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (direction z) (D v),horth,mul_zero,mul_zero,mul_zero,add_zero,
    norm_smul,norm_smul,direction_norm hz,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,sq_abs,sq_abs]

theorem radial_factor {r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    16*m^2/(1-ratio m r^2)^4 * (4*m/(2*r+m)^2)^2 = (1 + m/(2*r))^4 ∧
    radiusOfNorm m (ratio m r^2)^2 = (1 + m/(2*r))^4 * r^2 := by
  have h : 1-ratio m r^2 = 8*m*r/(2*r+m)^2 := by
    unfold ratio
    field_simp
    ring
  unfold radiusOfNorm
  rw [h]
  constructor <;> field_simp <;> ring

theorem metric_coeff (hm : 0 < m) (hz : z ∈ exterior m) (v : V) :
    spatialFactor m z * ‖v‖^2 =
      16*m^2/(1-lapse m z^2)^4 * (fderiv ℝ (lapse m) z v)^2 +
      radiusOfNorm m (lapse m z^2)^2 * ‖fderiv ℝ direction z v‖^2 := by
  have hr := exterior_pos hm hz
  obtain ⟨h₁,h₂⟩ := radial_factor hm hr
  rw [polar_square (norm_pos_iff.mp hr),lapse_rate hm hz v,mul_pow]
  change 16*m^2/(1-lapse m z^2)^4 * (4*m/(2*‖z‖+m)^2)^2 = spatialFactor m z at h₁
  change radiusOfNorm m (lapse m z^2)^2 = spatialFactor m z * ‖z‖^2 at h₂
  rw [h₂,mul_comm ((fderiv ℝ radial z v)^2),← mul_assoc _ ((4*m/(2*‖z‖+m)^2)^2),h₁]
  ring

end Polar

end JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
