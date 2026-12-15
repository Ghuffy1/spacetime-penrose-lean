import JSPPenrose.SearchRetainedSide

/-! Data on one side of the search needed to rule out a violating support set on the doubled exterior. -/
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

variable {R δ : ℝ}

structure SearchBand (base altered : SmoothInitialData M)
    (s k Δ δ : ℝ) (H U C L E : Set M) : Prop where
  negative : k < 0
  enlarged : 0 < δ ∧ k + δ < 0
  core : IsCompact H
  open_sheet : IsOpen U
  attachment : ∀ p ∈ U, p ∈ supportRegion base s k H → (𝓡∂ 3).IsInteriorPoint p
  closed_band : IsClosed C
  closed_retained : IsClosed L
  exterior : L ⊆ (supportRegion base s k H)ᶜ
  closed_rim : IsClosed E
  subset : E ⊆ H
  expansion : ExpansionBound base s (k+δ) E
  leaves : SignedLeaves altered s k Δ U C
  rim : ∀ p ∈ L, p ∉ E → L ∈ 𝓝 p
  beyond : ∀ p ∈ U, p ∉ C → L ∈ 𝓝 p ∧ p ∉ supportRegion base s (k+δ) H
  unchanged : ∀ p ∈ L, SameNear altered base p

variable [T2Space M]

theorem SignedInsertion.search_band [Fact (-R < R)] {hR : R < T.width}
    (h : SignedInsertion T P hR k W Δ δ m C ε r d l u scale result)
    (hs : SignedSearch data B σ k μ H)
    (ht : T.Represents (supportRegion data σ.factor k H))
    (hw : 0 < W) (hW : W < D) (hδ : 0 < δ) (hn : k+δ < 0)
    (hh : closedStrip T.chart R ⊆ H)
    (hsafe : supportRegion data σ.factor (k+δ) H ⊆
      _root_.interior (T.extendRegion (supportRegion data σ.factor k H) W)) :
    let Z := supportRegion data σ.factor k H
    SearchBand data result σ.factor k Δ δ H (T.sheet Z P) (T.band P W) (T.retained Z d)
      (T.extendRegion Z (2*d)) := by
  obtain ⟨hd,hdw⟩ := h.narrow
  obtain ⟨hDr,hrR⟩ := h.size
  have hwT : W < T.width := by linarith
  obtain ⟨hc,hi,he,_⟩ := h.adjoined hs ht hW hδ.le hh
  refine ⟨hs.negative,⟨hδ,hn⟩,hs.compact,FaceTube.sheet_open (supportRegion_closed _ _ _ _),
    (fun p hp ha => T.interior (hp.resolve_left (fun hh => hh ha)).1),
    (FaceTube.band_compact hR (by linarith) (by linarith)).isClosed,isOpen_interior.isClosed_compl,
    fun _ hp => ht.retained_outside hd hp,hc.isClosed,hi,he,h.leaves _ ?_,?_,?_,fun _ => h.on_retained ht⟩
  · exact fun _ hp => (ht.sheet_iff hp.2.1).mp hp.1
  · exact fun _ _ hp => FaceTube.retained_near hs.compact_region (by linarith : d ≤ 2*d)
      (hdw.trans hwT) hp
  intro p hp hpc
  have hq := ht.sheet_outside hw.le hwT hp hpc
  exact ⟨FaceTube.retained_near hs.compact_region (by linarith : d ≤ W) hwT hq,
    fun hz => hq (interior_subset (hsafe hz))⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
