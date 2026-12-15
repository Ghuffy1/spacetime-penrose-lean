import JSPPenrose.StaticSource

/-! Explicit positive inverse-fourth lower bound on the unscaled static tail. -/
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


variable {B C t m R ε r : ℝ} {x : E}

variable {g k : TensorField}


theorem scaled_fourth (hR : 0 < R) (hr : R ≤ r) :
    R^4/16 * r ^ (-(4:ℝ)) ≤ 1/(r/R+1)^4 := by
  have hp := hR.trans_le hr
  calc
    _ = 1/(r/R+r/R)^4 := by
      rw [Real.rpow_neg hp.le,show r ^ (4:ℝ) = r^4 by norm_cast]
      field_simp
      ring
    _ ≤ _ := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (add_le_add_right ((one_le_div hR).mpr hr) _) _)

theorem static_source_far (hB : 0 ≤ B) (hC : 0 ≤ C) (hm : 0 < m) (hr : m ≤ R)
    (he : 0 < ε) (hx : (B+1)*R ≤ ‖x‖) (hs : g =ᶠ[𝓝 x] staticMetric m) (hk : k x = 0) :
    ε*R/256 * ‖x‖ ^ (-(4:ℝ)) ≤ -coordinateSource g k (repairFactor B C R ε) x := by
  have hR := hm.trans_le hr
  have hu : R ≤ ‖x‖ := by nlinarith
  have hp := hR.trans_le hu
  rw [static_source B C hm hR he hp hs hk]
  have h := tailGain_far hB hC (by positivity : 0 ≤ m/(2*R))
    ((div_le_iff₀ (by positivity)).mpr (by linarith)) ((le_div_iff₀ hR).mpr hx)
  calc
    _ = ε/R^3 * (1/16) * (R^4/16 * ‖x‖ ^ (-(4:ℝ))) := by field_simp; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (static_size_bound hm (hr.trans hu))
      (by positivity)) ((scaled_fourth hR hu).trans h) (by positivity)
      (mul_nonneg (by positivity) (inv_pos.mpr (staticSize_pos hm hp)).le)

end JSPPenrose.RestCorrection
