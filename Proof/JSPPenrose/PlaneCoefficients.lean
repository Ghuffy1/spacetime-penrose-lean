import JSPPenrose.ExteriorPoint
import JSPPenrose.PlaneADM

/-! Normalization of the lapse, connection coefficients and radial factors in the second form. -/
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

local notation "V" => World
local notation "∂ᵥ" => spacePart

variable (b : Boost) {x : E}

theorem Boost.size_positive (x : E) : 0 < sizeAt b.m (b.radius x) := by
  change 0 < (1+b.scale x)^2
  have := b.scale_nonneg x
  positivity

theorem Boost.time_size (hx : b.m < ‖x‖) :
    sizeAt b.m (b.radius x) * timeAt b.m (b.radius x) =
      b.m * (b.radius x)⁻¹ ^ 3 * (1-b.scale x^2)⁻¹ := by
  have hr : 0 < b.radius x := b.positive.trans (hx.trans_le (b.expands x))
  change (1+b.scale x)^2 * timeCoeff (b.radius x) (b.scale x) = _
  rw [show 1-b.scale x^2 = (1-b.scale x)*(1+b.scale x) by ring,timeCoeff]
  have := b.scale_nonneg x
  have := sub_pos.mpr (b.outer_scale hx)
  field_simp
  unfold scale
  field_simp

theorem Boost.space_size (hx : b.m < ‖x‖) :
    sizeAt b.m (b.radius x) * spaceAt b.m (b.radius x) =
      -(b.m * (b.radius x)⁻¹ ^ 3) * (1+b.scale x)⁻¹ := by
  have hr : 0 < b.radius x := b.positive.trans (hx.trans_le (b.expands x))
  change (1+b.scale x)^2 * spaceCoeff (b.radius x) (b.scale x) = _
  have := b.scale_nonneg x
  unfold spaceCoeff
  field_simp
  unfold scale
  field_simp

theorem Boost.time_ratio (hx : b.m < ‖x‖) :
    lapseAt b.m (b.radius x)^2 / sizeAt b.m (b.radius x) * timeAt b.m (b.radius x) =
      b.m * (b.radius x)⁻¹ ^ 3 * (staticLapse (b.scale x)/(1+b.scale x)^6) := by
  have hr : 0 < b.radius x := b.positive.trans (hx.trans_le (b.expands x))
  change staticLapse (b.scale x)^2 / (1+b.scale x)^2 * timeCoeff (b.radius x) (b.scale x) = _
  have := b.scale_nonneg x
  have := sub_pos.mpr (b.outer_scale hx)
  unfold staticLapse timeCoeff
  field_simp
  unfold scale
  field_simp

end JSPPenrose.RestCorrection
