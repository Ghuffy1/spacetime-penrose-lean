import JSPPenrose.BrayExampleRays

/-! Splitting a velocity into radial and tangential parts gives the
sharp derivative bound for projection to the unit sphere. -/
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


theorem smooth_direction {z : V} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ direction z :=
  ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id

theorem direction_norm {z : V} (hz : z ≠ 0) : ‖direction z‖ = 1 := by
  rw [direction,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

theorem direction_bound {z : V} (hz : z ≠ 0) (v : V) :
    ‖z‖ * ‖fderiv ℝ direction z v‖ ≤ ‖v‖ := by
  let r : V → ℝ := fun x => ‖x‖
  let D := fderiv ℝ direction z
  let L := fderiv ℝ r z
  have hd : HasFDerivAt direction D z :=
    ((smooth_direction hz).differentiableAt (by simp)).hasFDerivAt
  have hr : HasFDerivAt r L z :=
    ((contDiffAt_norm (n:=∞) ℝ hz).differentiableAt (by simp)).hasFDerivAt
  have h₁ : (fun _ : V => (1:ℝ)) =ᶠ[𝓝 z] (fun y => ‖direction y‖^2) := by
    filter_upwards [eventually_ne_nhds hz] with y hy
    rw [direction_norm hy,one_pow]
  have h₂ : id =ᶠ[𝓝 z] r • direction := by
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
  have hpy : ‖v‖^2 = (‖z‖ * ‖D v‖)^2 + ‖L v • direction z‖^2 := by
    conv_lhs => rw [← hsplit]
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm (direction z) (D v),horth,mul_zero,mul_zero,mul_zero,add_zero,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)]
  exact le_of_sq_le_sq (by rw [hpy]; exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)

end JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
