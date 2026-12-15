import JSPPenrose.ProfileNativeFields

/-! Vanishing signed expansion on the open part retained between the two seam leaves. -/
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

set_option maxHeartbeats 380000

theorem FaceProfile.relative_interior (p : S × Icc a b)
    (h₁ : a < compactTime p) (h₂ : compactTime p < b)
    (hl : -P.depth p.1 < compactTime p) (hu : compactTime p < 0) :
    signedLevel P.outward σ.factor P.relativeTime p = 0 ∧
      mvfderiv (I:=𝓡∂ 3) P.relativeTime p ≠ 0 := by
  let A := P.nativePatch (a:=a) (b:=b)
  have hp := P.toNative_mem p h₁ h₂ hl hu
  have hh := A.level (e:=ProductCollar.interiorChart p.1) (f:=nativeTime) (g₀:=P.relativeTime)
    σ.factor hp (interiorChart_at p h₁ h₂)
    ((nativeTime_smooth.of_le (by simp)).contMDiffAt) ((P.relative_smooth.of_le (by simp)).contMDiffAt)
    (((P.toNative (a:=a) (b:=b)).open_source.eventually_mem hp).mono (fun z hz => P.native_time z hz))
  exact ⟨hh.1.symm.trans (P.native_level (P.toNative p)),hh.2.mp (P.native_regular (P.toNative p))⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
