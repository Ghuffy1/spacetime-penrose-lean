import JSPPenrose.PlaneContraction
import JSPPenrose.PlaneTangent

/-! Identification of the affine slice's second form with the explicit field used for the momentum limit. -/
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

theorem Boost.plane_normal (x : E) :
    b.frame.normal x = (Real.sqrt (b.redshift (b.scale x)))⁻¹ •
      (b.γ,(lapseAt b.m (b.radius x)/sizeAt b.m (b.radius x)) • b.p) := by
  change shiftNormal b.m b.γ b.spatial (fun _ => b.p) x = _
  rw [shiftNormal,b.shift_square]
  rfl

theorem Boost.pairing (x : E) : ⟪b.spatial x,b.p⟫ = b.γ*b.time x :=
  (real_inner_comm _ _).trans (b.time_spatial x)

theorem Boost.pair_basis (i : I) : ⟪b.spatial (spatialDirection i),b.p⟫ = b.γ*b.p i := by
  rw [b.pairing,b.time_direction]

theorem Boost.plane_form (hx : b.m < ‖x‖) : b.frame.form x = b.planeK x := by
  ext i j
  rw [SliceFrame.form,Matrix.of_apply,b.plane_bend hx,b.plane_normal,b.plane_tangent,
    b.plane_tangent]
  have ht : timeField b.m b.spatial x = timeAt b.m (b.radius x) • b.spatial x := rfl
  have hs : spaceField b.m b.spatial x = spaceAt b.m (b.radius x) • b.spatial x := rfl
  rw [ht,hs,plane_contraction _ _ _ _ _ _ (b.size_positive x) (b.spatial_direction x i)
    (b.spatial_direction x j) (b.spatial_basis i j) (b.pair_basis i) (b.pair_basis j)
    (b.pairing x),b.time_size hx,b.space_size hx,b.time_ratio hx]
  rw [show lapseAt b.m (b.radius x) = staticLapse (b.scale x) from rfl]
  simp only [planeK,Matrix.of_apply,normalScale,planeTerms,div_eq_mul_inv]
  ring

end JSPPenrose.RestCorrection
