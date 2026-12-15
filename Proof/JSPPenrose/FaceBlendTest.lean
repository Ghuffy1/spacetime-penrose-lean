import JSPPenrose.ProfileLeafOrder
import JSPPenrose.FaceProtectedBand

/-! Expansion of the individual regular tests on either side of the blended seam. -/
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

variable {W Δ : ℝ} {Ω : Set M}
set_option maxHeartbeats 390000

theorem FaceTube.blend_test (hk : k < 0) (hΔ : 0 < Δ)
    (hd : 0 < d) (hl : 1/2 < l) (ho : l < u) (hs : 0 < scale)
    (hE : ∀ p : S × Icc a b, compactTime p ∈ Icc (0:ℝ) W →
      signedLevel (T.blend P ha hb d l u scale) σ.factor compactTime p ∈ Ioo (k-Δ/4) (Δ/4))
    (p : S × Icc a b) (h₁ : a < compactTime p) (h₂ : compactTime p < b)
    (hp : -P.depth p.1 < compactTime p) (hw : compactTime p ≤ W) :
    signedLevel (T.blend P ha hb d l u scale) σ.factor (P.leafTest p) p ∈ Ioo (k-Δ/4) (Δ/4) ∧
      mvfderiv (I:=𝓡∂ 3) (P.leafTest p) p ≠ 0 := by
  unfold FaceProfile.leafTest
  split
  · rename_i hn
    obtain ⟨he,hr⟩ := P.relative_interior p h₁ h₂ hp hn
    have hi := T.inner_germ P ha hb hd hl ho hs p hn.le
    rw [signedLevel_local σ.factor (interiorChart_at p h₁ h₂)
      ((P.relative_smooth.of_le (by simp)).contMDiffAt) hi,he]
    exact ⟨⟨by linarith,by linarith⟩,hr⟩
  rename_i hn
  exact ⟨hE p ⟨le_of_not_gt hn,hw⟩,strip_regular p h₁ h₂⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
