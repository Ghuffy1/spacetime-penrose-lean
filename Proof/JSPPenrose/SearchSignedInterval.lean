import JSPPenrose.SearchTubeWindow
import JSPPenrose.ProfileExpansionZero

/-! The quantitative interval used in both signed barrier arguments, without any assumption on expansion of the added leaves. -/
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

variable [T2Space M] [Nonempty S]

theorem SearchFace.signed_interval (h : SearchFace N H) (hs : SignedSearch data B σ k μ H)
    (T : FaceTube (unshift N)) (P : FaceProfile (unshift N) σ D η)
    (ha : -T.width < a) (hb : b < T.width) (ha₀ : a < 0) (hb₀ : 0 < b)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ W > (0:ℝ), W < b ∧
      (∀ p : S × Icc a b, compactTime p ∈ Icc (0:ℝ) W →
        signedLevel (T.original ha hb) σ.factor compactTime p ∈ Ioo (k-Δ/4) (Δ/4)) ∧
      ∀ d > (0:ℝ), ∃ L > (0:ℝ), ∀ l u scale : ℝ, l < u → u < 1 → L ≤ scale →
        ∀ p : S × Icc a b, compactTime p ∈ Icc (0:ℝ) W →
          signedLevel (T.blend P ha hb d l u scale) σ.factor compactTime p ∈ Ioo (k-Δ/4) (Δ/4) := by
  have hk := hs.negative
  refine h.tube_window hs T P ha hb ha₀ hb₀ isOpen_Ioo (convex_Ioo _ _)
    ⟨by linarith,by linarith⟩ ?_
  intro p hp
  rw [P.outward_zero p ha₀ hb₀ hp]
  exact ⟨by linarith,by linarith⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
