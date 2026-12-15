import JSPPenrose.TwistZero
import JSPPenrose.TwistLocalIntegral

/-! From the signed face laws and arbitrarily small corrected end flux to a closed normalized shift. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000


set_option maxHeartbeats 2500000
variable {P : Static M} {m : ℝ} {S : Slice P} {C : P.Isotropic m}



variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {i : M → X} {x : X} {d : SmoothInitialData X}

variable {R : Potentials d}

namespace Restriction
open ContinuousLinearMap
variable (O : Restriction S R i)

variable [T2Space X]
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩
include O

theorem closed_shift (E : Twist.Equations R) (e : AsymptoticEnd X) (hm : 0 < m)
    (hu : ∀ x ∈ (𝓡∂ 3).interior X, 0 < R.u x)
    (hi : Set.range i = (𝓡∂ 3).interior X ∩ {x | 0 < R.N x})
    (faces : SignedFaces S i m) (ht : Twist.SmallTails R) : S.twistFree := by
  have h0 (z : X) (hz : z ∉ (𝓡∂ 3).interior X) : R.N z = 0 := by
    obtain ⟨_,_,_,_,A,B⟩ := faces z hz
    exact B.value A O
  have D : Twist.Conditions R :=
    ⟨E,hu,h0,O.integrable_defect E e hm hu hi faces⟩
  apply O.no_twist E
  intro y
  exact D.zero e ht (by rw [O.norm]; exact (P.bounds y).1)

end Restriction
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
