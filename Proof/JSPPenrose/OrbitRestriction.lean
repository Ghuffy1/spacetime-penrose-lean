import JSPPenrose.OrbitPullData

/-! Restriction of the potentials and the twist to a region of the physical manifold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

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


namespace Preserves
variable (H : Preserves g d i) (R : Potentials d)

def potentials : Potentials g where
  u := R.u ∘ i
  Y := pull i R.Y
  lapse := R.lapse.comp H.smooth
  shift y := H.toLocalMetric.reg (R.shift (i y))

include H

lemma time (y : M) : (H.potentials R).u y = R.u (i y) := rfl

lemma space (y : M) : φ y ((H.potentials R).Y y) = R.Y (i y) :=
  H.toLocalMetric.push_pull _ y

lemma norm (y : M) : (H.potentials R).N y = R.N (i y) := by
  rw [Potentials.N,H.time,H.metric,H.space,Potentials.N]

lemma shift_d (v : SpatialTangent y) :
    φ y (g.connection (H.potentials R).Y y v) = d.connection R.Y (i y) (φ y v) :=
  H.toLocalMetric.connection (R.shift _) v

lemma angular_d (v : SpatialTangent y) :
    φ y (rotation (H.potentials R) y v) = rotation R (i y) (φ y v) := by
  rw [rotation,add_apply,smul_apply,map_add,map_smul,H.shift_d,H.push_shape,H.time]
  rfl

lemma electric_d (y : M) : φ y (electric (H.potentials R) y) = electric R (i y) := by
  change φ y (g.gradient (R.u ∘ i) y + shape g y ((H.potentials R).Y y)) = _
  rw [map_add,H.toLocalMetric.gradient R.u R.lapse,H.toLocalMetric.push_pull,
    H.push_shape,H.space]
  rfl

lemma electric_pull : electric (H.potentials R) = pull i (electric R) := by
  funext y
  exact (H.toLocalMetric.invertible y).injective
    ((H.electric_d R y).trans (H.toLocalMetric.push_pull _ y).symm)

lemma twist_d (v : SpatialTangent y) :
    φ y (q (H.potentials R) y v) = q R (i y) (φ y v) := by
  rw [q,map_sub,map_sub,map_smul,map_smul,map_smul,H.metric,H.metric,H.space,H.electric_d,
    H.angular_d,H.time,q]

end Preserves
end Robinson
end JSPPenrose.FixedProfileJet.ExhaustionData
