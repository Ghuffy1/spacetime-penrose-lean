import JSPPenrose.EndFlatFrame
import JSPPenrose.EndMetricFlux

/-! Reduction of the asymptotic problem to an exterior scalar divergence equation with a fixed flux. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

open EmbeddedSurface
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
variable {T : Type*} [TopologicalSpace T] [ChartedSpace SurfacePoint T] [IsManifold (𝓡 2) ∞ T]
  {Y : EmbeddedSurface X T} {p : T}
  {n : ∀ p, SpatialTangent (Y.map p)} {σ : T → Bool} {m : ℝ}
  {f : X → ℝ}

open SchwarzschildGraph
variable (H : Equations R) (L : Patch.SignedSurface Y R n σ m)

variable [T2Space X] [T2Space T] [CompactSpace T]
    {a b : T → ℝ} {Z : SurfaceVectorField T}
    (cover : Set.range Y.map = (𝓡∂ 3).boundary X)
    (hm : 0 < m) (hu : ∀ x ∈ (𝓡∂ 3).interior X, 0 < R.u x)
    (h : FaceTest.Tests Y d (R.u ∘ Y.map) a Z b)

local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩


variable [ConnectedSpace X] [NoncompactSpace X] [Nonempty T]
  {e : AsymptoticEnd X} {t : ℝ} {v : SpatialPoint}
  (A : StationaryEnd e R t v)
include H L cover hm hu h A


local notation "E" => SpatialPoint
local notation "J" => axesMap (stationaryBoost A hm)
open Develop

structure ScalarEnd (w : E → ℝ) (V : E → E) (B : E → Form E) (m : ℝ) : Prop where
  limit : Falloff w 1
  rates : Falloff B (euclidean E)
  regular : ∀ᶠ z in cocompact E, ContDiffAt ℝ ∞ w z
  vector : ∀ᶠ z in cocompact E, ContinuousAt V z
  frame : ∀ᶠ z in cocompact E, Framed (B z)
  equation : ∀ᶠ z in cocompact E, B z (V z) = fderiv ℝ w z
  conserved : NormalFlux V m

theorem scalar_end
    (area : d.surfaceAreaMeasure.real ((𝓡∂ 3).boundary X) = 16 * Real.pi * m^2) :
    ScalarEnd (A.profile hm) (A.outflow hm) (A.coefficient hm) m := by
  refine ⟨A.profile_rate hm,A.coefficient_rate hm,A.profile_smooth hm,?_,?_,?_,
    normal_flux H L cover hm hu h A area⟩
  · filter_upwards [(tends_axes (J).symm).eventually (far_target e)] with z hz
    exact (show ContinuousAt (fun _ : E => t⁻¹) z from continuousAt_const).smul ((J).continuous.continuousAt.comp
      ((raw_smooth (R := R) hz).continuousAt.comp (J).symm.continuous.continuousAt))
  · obtain ⟨P,S,⟨O⟩,_,_,he⟩ := construct_static H L cover hm hu h A
    filter_upwards [O.adapted_far A hm he,
      (A.factor_rate hm).limit.eventually_const_lt zero_lt_one] with z hz hp
    have hf := frame_target _ P.h hz
    rw [O.adapted_orbit A hm hz] at hf
    exact hf.scale hp
  have ht := tends_axes (J).symm
  filter_upwards [ht.eventually (far_target e),
    (A.norm.limit.comp ht).eventually_const_lt zero_lt_one,
    (A.lapse.limit.comp ht).eventually_const_lt A.time] with z hz hn ht'
  exact A.weighted_gradient hm H hz hn ht' (intrinsic_vanish H L cover hm hu h A hn)

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
