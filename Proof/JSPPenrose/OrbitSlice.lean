import JSPPenrose.OrbitRegion

/-! The actual orbit metric and stationary slice satisfy the restriction and tensor identities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Orbit
open Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

local notation "δ" => mvfderiv (I := 𝓡∂ 3)


variable (H : Timelike R)
include H


lemma physical_stationary (v w : SpatialTangent x) :
    d.metric.inner x (d.connection R.Y x v) w +
      d.metric.inner x v (d.connection R.Y x w) +
      2 * R.u x * d.secondFundamentalForm x v w = 0 := by
  rw [d.metric.symm x v]
  simp only [shift_d H,map_smul,smul_apply,smul_eq_mul,map_sub,sub_apply,shape_pair,
    d.tensor_symmetric x w v,a,b]
  ring

lemma physical_quotient (v w : SpatialTangent x) :
    (metric H).metric.inner x v w =
      d.metric.inner x v w + d.metric.inner x (R.Y x) v * d.metric.inner x (R.Y x) w / L R x ^ 2 := by
  rw [L_sq H,orbit_pair,shift H,map_smul,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,scale,a]
  ring

end Robinson.Orbit

namespace Robinson
open SmoothInitialData SmoothFlow FiberBundle ContinuousLinearMap

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {y : M} {d : SmoothInitialData X} {g : SmoothInitialData M} {i : M → X}
  {U V W : SpatialVectorField X}

set_option maxHeartbeats 2500000

open Twist LocalMetric
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "φ" => mfderiv (𝓡∂ 3) (𝓡∂ 3) i


variable [T2Space M] [T2Space X] [ConnectedSpace X] {R : Potentials d}
namespace Orbit


namespace Region
variable (B : Region g R i)


def slice : Slice B.model where
  g := g
  u := B.A.u
  X := B.A.Y
  regular := B.A.shift
  smooth := B.A.lapse
  positive := B.vacuum.positive
  lapse y := L_sq B.vacuum y
  quotient _ := physical_quotient B.vacuum
  stationary _ := physical_stationary B.vacuum

def restriction : Restriction B.slice R i where
  openMap := B.openMap
  smooth := B.smooth
  r := B.r
  inverse := B.inverse
  r_reg := B.r_reg
  first := B.metric
  second := B.tensor
  lapse := B.toPreserves.time R
  shift := B.toPreserves.space R

end Region
end Orbit
end Robinson
end JSPPenrose.FixedProfileJet.ExhaustionData
