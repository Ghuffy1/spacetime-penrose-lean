import JSPPenrose.TwistConnection
import JSPPenrose.EndPhysicalRigidity

/-! Transfer vanishing of the smooth twist to the intrinsic normalized shift on the positive set. -/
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

include O

lemma local_metric : LocalMetric S.g d i := ⟨O.smooth,O.first⟩

lemma pull_shift : LocalMetric.pull i R.Y = S.X := by
  funext y
  apply (O.local_metric.invertible y).injective
  rw [O.local_metric.push_pull,O.shift]

lemma connection_shift (y : M) (v w : SpatialTangent y) :
    S.g.metric.inner y (S.g.connection S.X y v) w =
      d.metric.inner (i y)
        (d.connection R.Y (i y) (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y v))
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y w) := by
  have h := O.local_metric.connection_pair (R.shift (i y)) v w
  rwa [O.pull_shift] at h

lemma shift_pair (y : M) (v : SpatialTangent y) :
    S.g.metric.inner y (S.X y) v =
      d.metric.inner (i y) (R.Y (i y)) (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y v) := by
  rw [O.first,O.shift]

lemma dN (y : M) (v : SpatialTangent y) :
    mvfderiv (I := 𝓡∂ 3) P.s y v =
      mvfderiv (I := 𝓡∂ 3) R.N (i y) (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y v) := by
  rw [← O.transport R.N R.regular,show R.N ∘ i = P.s from funext O.norm]

theorem no_twist (H : Twist.Equations R)
    (hv : ∀ y : M, Twist.numerator R (i y) = 0) : S.twistFree := by
  intro y v w
  have hn : 0 < R.N (i y) := by rw [O.norm]; exact (P.bounds y).1
  have hu : 0 < R.u (i y) := by rw [← O.lapse]; exact S.positive y
  rw [O.connection_shift,O.connection_shift,O.dN,O.dN,O.shift_pair,O.shift_pair,← O.norm]
  exact H.closed hu (H.of_numerator hn (hv y)) _ _

end Restriction
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
