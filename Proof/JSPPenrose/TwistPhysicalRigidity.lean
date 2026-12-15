import JSPPenrose.TwistOriginalTails

/-! No independent twist or corrected-flux hypothesis in the stationary realization theorem. -/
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

variable [T2Space X] [ConnectedSpace X] [NoncompactSpace X]
  {e : AsymptoticEnd X} {t : ℝ} {v : SpatialPoint}
  {T : Type*} [TopologicalSpace T] [T2Space T] [ChartedSpace SurfacePoint T]
  [IsManifold (𝓡 2) ∞ T] [CompactSpace T]
  {Y : EmbeddedSurface X T} {a b : T → ℝ} {W : SurfaceVectorField T}
  {n : ∀ p, SpatialTangent (Y.map p)} {σ : T → Bool}

include O

theorem stationary_rigidity (Q : Twist.Equations R) (A : Twist.StationaryEnd e R t v)
    (hm : 0 < m) (hu : ∀ x ∈ (𝓡∂ 3).interior X, 0 < R.u x)
    (hi : Set.range i = (𝓡∂ 3).interior X ∩ {x | 0 < R.N x})
    (E : Static.EndData P m (comap i (cocompact X)))
    (H : Patch.FaceAtlas Y n S i) (L : Patch.SignedSurface Y R n σ m)
    (h : FaceTest.Tests Y d (R.u ∘ Y.map) a W b) :
    ∃ B, Patch.Realizes d m B := by
  have faces := H.trace O L h
  have ht := O.closed_shift Q e hm hu hi faces (A.tails Q)
  have he : ∀ᶠ x in cocompact X, x ∈ Set.range i := by
    filter_upwards [A.norm_limit.eventually_const_lt zero_lt_one] with x hx
    rw [hi]
    refine ⟨?_,hx⟩
    by_contra he
    obtain ⟨_,_,_,_,J,K⟩ := faces x he
    exact hx.ne' (K.value J O)
  exact O.physical_rigidity hm hu (fun x => (Q.active x).2.1) hi ht E he H L h

end Restriction
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
