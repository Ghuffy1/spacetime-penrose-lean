import JSPPenrose.CoulombPotential
import JSPPenrose.EulerFlux

/-! Spatial derivatives of the boosted Newtonian potential. -/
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

def Boost.radius (b : Boost) (x : E) : ℝ := ‖b.spatial x‖

def Boost.axis (b : Boost) (i : I) (x : E) : ℝ := x i + b.p i * b.time x

def Boost.potential (b : Boost) : E → ℝ := coulomb ∘ b.spatial

theorem Boost.regular : ContDiff ℝ ∞ b.potential := coulomb_smooth.comp b.spatial.contDiff

theorem Boost.potential_eq {x : E} (hx : 3 ≤ ‖x‖) :
    b.potential x = (b.radius x)⁻¹ := coulomb_value (hx.trans (b.expands _))

theorem Boost.time_direction (i : I) : b.time (spatialDirection i) = b.p i := by
  simp [time,dot_components,spatialDirection]

theorem Boost.spatial_direction (x : E) (i : I) :
    ⟪b.spatial x,b.spatial (spatialDirection i)⟫ = b.axis i x := by
  rw [b.spatial_inner,b.time_direction]
  simp [dot_components,spatialDirection,axis,mul_comm]

theorem Boost.axis_contract (x : E) :
    (∑ i, b.p i * b.axis i x) = b.γ ^ 2 * b.time x := by
  simp only [axis,mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul,
    ← norm_components,← dot_components,b.shell,time]
  ring

theorem Boost.directional (x v : E) (hx : 3 < ‖x‖) :
    fderiv ℝ b.potential x v =
      -(b.potential x ^ 3) * (⟪x,v⟫ + b.time x * b.time v) := by
  have ht := coulomb_diff (hx.trans_le (b.expands _))
  rw [b.potential_eq hx.le,potential,fderiv_comp x ht.differentiableAt
    b.spatial.differentiableAt,ht.fderiv,b.spatial.fderiv]
  change -(b.radius x)⁻¹ ^ 3 * ⟪b.spatial x,b.spatial v⟫ = _
  rw [b.spatial_inner]

theorem Boost.potential_partial (x : E) (hx : 3 < ‖x‖) (i : I) :
    ∂ₑ i b.potential x = -(b.potential x ^ 3) * b.axis i x := by
  rw [partialDerivative,b.directional _ _ hx,← b.spatial_inner,b.spatial_direction]

end JSPPenrose.RestCorrection
