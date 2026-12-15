import JSPPenrose.BandRestoredMargin
import JSPPenrose.SignedCapBand

/-! A local insertion with a restored constant trace term. This describes the band before extending and tapering the terminal cylinder. -/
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

def FaceTube.translate (T : FaceTube X) (σ : HorizonSign) (r : ℝ) :
    FaceTube (translatedNormal X σ r) :=
  ⟨T.width,T.positive,T.chart,T.source,T.zero,T.forward,T.backward,T.interior,T.velocity⟩

omit [CompactSpace S] in
theorem FaceTube.Represents.translate (h : T.Represents (supportRegion data σ.factor k H)) (r : ℝ) :
    (T.translate σ r).Represents (supportRegion (translateData data σ r) σ.factor (k-r) H) := by
  rw [translateData.region]
  exact ⟨h.frontier,h.side,h.inward⟩

structure ShiftedInsertion (T : FaceTube X) (σ : HorizonSign) (D η : ℝ)
    {R : ℝ} [Fact (-R < R)] (hw : R < T.width)
    (k Δ a₀ m ε cap : ℝ) (H : Set M) where
  r : ℝ
  offset_range : k < r ∧ r < 0
  P : FaceProfile (translatedNormal X σ r) σ D η
  C : ℝ
  localData : BandedInsertion (T.translate σ r) P (R:=R) hw (k-r) Δ (a₀- -r) m C ε cap H
  slack : ∀ p ∈ (T.translate σ r).band P localData.W,
    TraceSlack (translateData localData.result σ (-r)) a₀ p

namespace ShiftedInsertion

variable (I : ShiftedInsertion T σ D η hw k Δ a₀ m ε cap H)

def result : SmoothInitialData M := translateData I.localData.result σ (-I.r)
def region : Set M := (T.translate σ I.r).sheet (supportRegion data σ.factor k H) I.P
def collar : Set M := (T.translate σ I.r).band I.P I.localData.W
def retained : Set M := T.retained (supportRegion data σ.factor k H) I.localData.d
def rim : Set M := T.extendRegion (supportRegion data σ.factor k H) (2*I.localData.d)

theorem band : SearchBand data I.result σ.factor k Δ I.localData.δ H I.region I.collar
    I.retained I.rim := by
  have h := translated_band I.localData.band I.offset_range.2.le
  rw [translateData.region] at h
  exact h

theorem off (hp : p ∉ closedStrip T.chart R) : SameNear I.result data p := by
  have h := translateData.same σ (-I.r) (I.localData.control.off p hp)
  rwa [translateData.undo] at h

theorem metric (hp : p ∈ I.collar) (he : p ∉ supportRegion data σ.factor k H) :
    FormError data I.result ε p := by
  have h := I.localData.control.metric p hp
  rw [translateData.region] at h
  exact h he

theorem subset : I.collar ⊆ closedStrip T.chart R :=
  I.localData.control.subset

end ShiftedInsertion

end JSPPenrose.FixedProfileJet.ExhaustionData
