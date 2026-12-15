import JSPPenrose.PlanePatch

/-! Comparison of the affine tangents with the explicit metric and connection term. -/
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

theorem Boost.spatial_basis (i j : I) :
    ⟪b.spatial (spatialDirection i),b.spatial (spatialDirection j)⟫ =
      (1:CovariantTensor) i j + b.p i*b.p j := by
  rw [b.spatial_inner,b.time_direction,b.time_direction]
  simp [spatialDirection,dot_components,Matrix.one_apply,eq_comm]

theorem Boost.time_part (i : I) :
    ∂ᵥ i b.time = fun _ => b.p i := by
  funext x
  rw [spacePart,b.time_diff]
  exact b.time_direction i

theorem Boost.space_part (i : I) :
    ∂ᵥ i (fun y => b.spatial y) = fun _ => b.spatial (spatialDirection i) := by
  funext x
  rw [spacePart,b.spatial.fderiv]

theorem Boost.plane_tangent (x : E) (i : I) :
    paramT b.m b.time b.spatial i x =
      (lapseAt b.m (b.radius x)*b.p i,
        sizeAt b.m (b.radius x) • b.spatial (spatialDirection i)) := by
  simp only [paramT,b.time_part,b.space_part,radius]

theorem Boost.plane_metric : b.frame.metric = b.planeMetric := by
  ext x i j
  change lor (paramT b.m b.time b.spatial i x) (paramT b.m b.time b.spatial j x) = _
  rw [b.plane_tangent,b.plane_tangent]
  simp only [planeMetric,Matrix.of_apply,lor,real_inner_smul_left,real_inner_smul_right,
    b.spatial_basis,lapseAt,sizeAt,staticFactor,scale,potentialAt]
  ring

theorem Boost.plane_bend (hx : b.m < ‖x‖) (i j : I) :
    b.frame.cov i (b.frame.tangent j) x =
      bendTerm (timeField b.m b.spatial x) (spaceField b.m b.spatial x)
        (paramT b.m b.time b.spatial i x) (paramT b.m b.time b.spatial j x) := by
  change (paramFrame b.m b.time b.spatial (shiftNormal b.m b.γ b.spatial (fun _ => b.p))).cov
      i (paramT b.m b.time b.spatial j) x = _
  rw [param_bend (b.exterior hx) b.time_smooth.contDiffAt b.spatial.contDiff.contDiffAt,
    b.time_part,b.space_part]
  simp [spacePart]

end JSPPenrose.RestCorrection
