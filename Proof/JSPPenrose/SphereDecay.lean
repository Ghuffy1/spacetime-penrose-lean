module

public import JSPPenrose.ConformalDecay

/-!
Decay faster than the inverse square gives a vanishing integral on
expanding coordinate spheres with the established area normalization.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory
open scoped Topology

theorem coordinateSphereIntegral_tendsto_zero_of_power_decay
    (function : SpatialPoint → ℝ) (exponent constant radius : ℝ)
    (hexponent : 2 < exponent) (hradius : 0 < radius)
    (hbound : ∀ point : SpatialPoint, radius < ‖point‖ →
      ‖function point‖ ≤ constant * ‖point‖ ^ (-exponent)) :
    Tendsto (fun r => coordinateSphereIntegral r function) atTop (𝓝 0) := by
  apply squeeze_zero_norm'
  · filter_upwards [eventually_gt_atTop radius] with r hr
    have hrpositive : 0 < r := hradius.trans hr
    have hscale (direction : SpatialUnitSphere) : ‖r • (direction : SpatialPoint)‖ = r := by
      have hunit : ‖(direction : SpatialPoint)‖ = 1 := by simp
      rw [norm_smul, Real.norm_of_nonneg hrpositive.le, hunit, mul_one]
    have hpoint (direction : SpatialUnitSphere) :
        ‖function (r • (direction : SpatialPoint))‖ ≤ constant * r ^ (-exponent) := by
      simpa only [hscale] using hbound (r • (direction : SpatialPoint)) (by rwa [hscale])
    calc
      _ ≤ 4 * Real.pi * r ^ 2 * (constant * r ^ (-exponent)) :=
        norm_coordinateSphereIntegral_le r function hpoint
      _ = (4 * Real.pi * constant) * (r ^ 2 * r ^ (-exponent)) := by ring
      _ = (4 * Real.pi * constant) * r ^ (-(exponent - 2)) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_add hrpositive]
        congr 2
        ring
  · simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (show 0 < exponent - 2 by linarith)).const_mul (4 * Real.pi * constant)

end

end JSPPenrose
