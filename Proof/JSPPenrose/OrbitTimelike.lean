import JSPPenrose.OrbitPullDerivative
import JSPPenrose.OrbitRestriction

/-! On the positive-norm region, saturation removes matter and gives the vacuum orbit equations. -/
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
variable (H : Preserves g d i)
include H


variable {R : Potentials d} (Q : Equations R) [T2Space X]

omit H [T2Space X] in
lemma matter_zero (Q : Equations R) {x : X} (hu : 0 < R.u x) (hn : 0 < R.N x)
    (v : SpatialTangent x) : d.momentumCovector x v = 0 := by
  have hm := (mul_eq_zero.mp (Q.active x).null).resolve_right hn.ne'
  have hh := (Q.active x).pairing v
  rw [hm,zero_mul,add_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left hu.ne'

include Q

theorem timelike (hu : ∀ y, 0 < R.u (i y)) (hn : ∀ y, 0 < R.N (i y))
    (ht : ∀ y, Vanishes R (i y)) : Orbit.Timelike (H.potentials R) := by
  let A := H.toLocalMetric
  refine ⟨hu,fun y => by rw [H.norm]; exact hn y,?_,?_,?_,?_⟩
  · intro y v
    apply (A.invertible y).injective
    rw [H.twist_d,map_zero,ht y]
  · intro y
    rw [H.electric_pull,A.divergence (electric_reg R _),Q.balance]
  · intro y
    change g.vectorDivergence (pull i R.Y) y = _
    rw [A.divergence (R.shift _),H.time,H.mean,Q.div_shift]
  · intro y v w
    have h := Q.second (i y) (φ y v) (φ y w)
    rw [matter_zero Q (hu y) (hn y),matter_zero Q (hu y) (hn y),
      mul_zero,mul_zero,add_zero,zero_div,add_zero] at h
    have he : (H.potentials R).u = R.u ∘ i := rfl
    rw [he,A.hessian R.u R.lapse,H.derivative,H.space,H.tensor,H.tensor,H.shift_d,H.shift_d,
      A.ricci,H.mean,H.tensor,H.tensor,H.push_shape,Function.comp_apply]
    exact h

end Preserves
end Robinson
end JSPPenrose.FixedProfileJet.ExhaustionData
