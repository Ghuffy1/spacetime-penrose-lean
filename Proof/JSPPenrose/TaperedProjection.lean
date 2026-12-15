import JSPPenrose.TubeNormalizedVectors
import JSPPenrose.InsertionProjectionBound
import JSPPenrose.StripLength

/-! The horizontal projection bound in uniform-depth coordinates for all vectors on the attached side. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {S : Type*} [TopologicalSpace S]
    {c : OpenPartialHomeomorph (ℝ × S) M} {r t : ℝ}
    {σ : HorizonSign} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {A H : Set M} {μ : ℝ}

variable [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {Y : EmbeddedSurface M S} {N : Y.UnitNormalField (data.traceShift σ k)}

open EmbeddedSurface

variable {X : Y.UnitNormalField data} {D η : ℝ}

variable [CompactSpace S]

open NormalCollarData

variable {a b : ℝ} [Fact (a < b)]

attribute [local instance] faceStripAtlas faceStripSmooth


open RestCorrection

variable {T : FaceTube X} {P : FaceProfile X σ D η}
    {d l u scale m : ℝ} {ha : -T.width < a} {hb : b < T.width}

variable {ε C : ℝ}



open EmbeddedSurface.UnitNormalField

variable {W Δ : ℝ} {Ω : Set M}
set_option maxHeartbeats 390000

variable {R α cap : ℝ} {V : Set M}

open EmbeddedSurface



variable {β L a₀ : ℝ} [Fact (-R < R)] {hw : R < T.width}
attribute [local instance] faceProfileInterval faceProfileAtlas faceProfileSmooth

variable [T2Space M]
variable (J : TaperedInsertion T σ D η hw k Δ a₀ m ε cap H)

open ProductCollar

local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)
variable (A : DepthClock J.profile.depth)

namespace TaperedInsertion

def strip := J.tube.normalized J.profile A

theorem projection {x : ℝ × S} (hx : x ∈ (J.strip A).target)
    (ht : x.1 ∈ Icc (-1:ℝ) 0) (v : ℝ × SurfacePoint) :
    (1+η)⁻¹^2 * Y.inducedMetric data x.2 v.2 v.2 ≤
      stripNorm J.result (J.strip A).symm x v ^ 2 := by
  let E := J.tube.normalized J.profile A
  let p := E.symm x
  let w := mfderiv 𝓟₃ (𝓡∂ 3) E.symm x v
  have hm := J.tube.normalized_chart J.profile A hx
  have hh := J.tube.normalized_times J.profile A hx ht
  have hg := J.shift.localData.signed.horizontal hm hh w
  have h' : (1+η)⁻¹^2 * Y.inducedMetric data (J.tube.exit J.profile p).1
        (mfderiv (𝓡∂ 3) model (J.tube.exit J.profile) p w).1
        (mfderiv (𝓡∂ 3) model (J.tube.exit J.profile) p w).1 ≤
        J.result.metric.inner p w w := hg.trans (J.metric_lower p w)
  have hd : (mfderiv (𝓡∂ 3) model (J.tube.exit J.profile) p w).1 = v.2 :=
    J.tube.normalized_horizontal J.profile A hx v
  have he : (J.tube.exit J.profile p).1 = x.2 := J.tube.normalized_base J.profile A hx
  rw [hd,he] at h'
  unfold stripNorm
  rw [J.result.tangentNorm_sq]
  exact h'

end TaperedInsertion

end JSPPenrose.FixedProfileJet.ExhaustionData
