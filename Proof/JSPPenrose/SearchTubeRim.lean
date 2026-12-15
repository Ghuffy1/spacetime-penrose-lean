import JSPPenrose.FaceInsertionLeaves

/-! After fixing the tolerance in the original search, take a thinner strip on which all exterior levels satisfy that stricter upper bound. -/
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

variable [T2Space M]

theorem SearchFace.rim_control (h : SearchFace N H) (hs : SignedSearch data B σ k μ H)
    (T : FaceTube (unshift N)) (ha : -T.width < a) (hb : b < T.width)
    (ha₀ : a < 0) (hb₀ : 0 < b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w > (0:ℝ), w < b ∧ ∀ p : M, p ∈ T.chart.target → (T.chart.symm p).1 ∈ Icc (0:ℝ) w →
      signedLevel data σ.factor (collarTime T.chart) p < k+δ ∧
      mvfderiv (I:=𝓡∂ 3) (collarTime T.chart) p ≠ 0 := by
  obtain ⟨w,hw,hw',hE⟩ := h.original_window hs T ha hb ha₀ hb₀
    (V:=Iio (k+δ)) isOpen_Iio (show k < k+δ by linarith)
  refine ⟨w,hw,hw',?_⟩
  intro p hp hpt
  have hl := ha₀.trans_le hpt.1
  have hu := hpt.2.trans_lt hw'
  have hi : p ∈ inverseStrip (left:=a) (right:=b) T.chart := ⟨hp,hl,hu⟩
  let q := compactInverse (left:=a) (right:=b) T.chart p
  have he : compactTime q = (T.chart.symm p).1 := by
    change (projIcc a b (Fact.out : a < b).le (T.chart.symm p).1).val = _
    rw [projIcc_of_mem (Fact.out : a < b).le ⟨hl.le,hu.le⟩]
  have h₁ := hl.trans_eq he.symm
  have h₂ := he.trans_lt hu
  have hq := T.original_level ha hb q h₁ h₂ σ.factor
  have hm : compactMap T.chart q = p := compactMap_compactInverse T.chart p hi
  rw [hm] at hq
  exact ⟨hq.1.trans_lt (hE q (by rwa [he])),hq.2.mpr (strip_regular q h₁ h₂)⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
