import JSPPenrose.ProfileNativeMap

/-! The change of coordinates carries the metric and signed second fundamental form exactly to the common strip. -/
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

variable {result : SmoothInitialData M}

open EmbeddedSurface.UnitNormalField

attribute [local instance] faceProfileInterval faceProfileAtlas faceProfileSmooth

variable (P : FaceProfile X σ D η)
open ProductCollar
set_option maxHeartbeats 380000

theorem FaceProfile.native_metric (p : S × Icc a b) (hp : p ∈ (P.toNative (a:=a) (b:=b)).source)
    (v w : SpatialTangent p) :
    P.actual.metric.inner (P.toNative p) (mfderiv (𝓡∂ 3) (𝓡∂ 3) P.toNative p v)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) P.toNative p w) = (P.outward (a:=a) (b:=b)).metric.inner p v w := by
  change metricForm Y data (collarLapse P.first P.second P.scale)
    (collarFactor P.first P.second (X.seamInitialCoefficient σ) P.terminal P.length P.scale) (rechartedInclusion (P.toNative p))
    (mfderiv (𝓡∂ 3) model rechartedInclusion (P.toNative p)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) P.toNative p v))
    (mfderiv (𝓡∂ 3) model rechartedInclusion (P.toNative p)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) P.toNative p w)) =
    metricForm Y data (collarLapse P.first P.second P.scale)
    (collarFactor P.first P.second (X.seamInitialCoefficient σ) P.terminal P.length P.scale) (P.direct p)
      (mfderiv (𝓡∂ 3) model P.direct p v) (mfderiv (𝓡∂ 3) model P.direct p w)
  rw [P.native_vector p hp v,P.native_vector p hp w,P.native_value p hp]

theorem FaceProfile.native_tensor (p : S × Icc a b) (hp : p ∈ (P.toNative (a:=a) (b:=b)).source)
    (v w : SpatialTangent p) :
    P.actual.secondFundamentalForm (P.toNative p) (mfderiv (𝓡∂ 3) (𝓡∂ 3) P.toNative p v)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) P.toNative p w) = (P.outward (a:=a) (b:=b)).secondFundamentalForm p v w := by
  simp only [FaceProfile.actual,FaceProfile.outward,SmoothInitialData.affineSecondFundamental,
    _root_.add_apply,_root_.smul_apply,smul_eq_mul,zero_mul,add_zero]
  apply congrArg ((-σ.factor) * ·)
  change tensorForm Y data (collarLapse P.first P.second P.scale)
    (collarFactor P.first P.second (X.seamInitialCoefficient σ) P.terminal P.length P.scale)
    (collarCoefficient (X.seamInitialCoefficient σ) P.terminal P.length)
    (collarCorrection P.terminal P.height P.length P.regularizer)
    (collarDrift (X.signedStabilityDrift σ)) (rechartedInclusion (P.toNative p))
    (mfderiv (𝓡∂ 3) model rechartedInclusion (P.toNative p)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) P.toNative p v))
    (mfderiv (𝓡∂ 3) model rechartedInclusion (P.toNative p)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) P.toNative p w)) =
    tensorForm Y data (collarLapse P.first P.second P.scale)
    (collarFactor P.first P.second (X.seamInitialCoefficient σ) P.terminal P.length P.scale)
    (collarCoefficient (X.seamInitialCoefficient σ) P.terminal P.length)
    (collarCorrection P.terminal P.height P.length P.regularizer)
    (collarDrift (X.signedStabilityDrift σ)) (P.direct p)
      (mfderiv (𝓡∂ 3) model P.direct p v) (mfderiv (𝓡∂ 3) model P.direct p w)
  rw [P.native_vector p hp v,P.native_vector p hp w,P.native_value p hp]

def FaceProfile.nativePatch : CommonPatch P.actual (P.outward (a:=a) (b:=b)) where
  map := (P.toNative (a:=a) (b:=b)).symm
  smooth := P.fromNative_smooth (a:=a) (b:=b)
  back := P.toNative_smooth (a:=a) (b:=b)
  metric := P.native_metric
  tensor := P.native_tensor

end JSPPenrose.FixedProfileJet.ExhaustionData
