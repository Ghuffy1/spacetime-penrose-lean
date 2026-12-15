import JSPPenrose.SearchAdaptedTube
import JSPPenrose.ProfileTraceClosed
import JSPPenrose.InsertionBandControl

/-! Choose the protected interval before its threshold increase, then insert inside the prescribed neighborhood with the stated energy and trace budget. -/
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

variable {R α cap : ℝ} {V : Set M}

open EmbeddedSurface



structure BandedInsertion (T : FaceTube X) (P : FaceProfile X σ D η)
    {R : ℝ} [Fact (-R < R)] (hR : R < T.width)
    (k Δ α m C ε cap : ℝ) (H : Set M) where
  result : SmoothInitialData M
  W : ℝ
  δ : ℝ
  r : ℝ
  d : ℝ
  l : ℝ
  u : ℝ
  scale : ℝ
  width : 0 < W ∧ W < D
  cap_bound : d < cap
  represents : T.Represents (supportRegion data σ.factor k H)
  signed : SignedInsertion T P hR k W Δ δ m C ε r d l u scale result
  band : SearchBand data result σ.factor k Δ δ H
    (T.sheet (supportRegion data σ.factor k H) P) (T.band P W)
    (T.retained (supportRegion data σ.factor k H) d) (T.extendRegion (supportRegion data σ.factor k H) (2*d))
  control : BandControl data result σ.factor k α ε H (T.band P W) (closedStrip T.chart R)

variable [T2Space M] [SigmaCompactSpace M] [Nonempty S]

theorem SearchFace.banded_insertion (h : SearchFace N H) (hs : SignedSearch data B σ k μ H)
    (T : FaceTube (unshift N)) (P : FaceProfile (unshift N) σ D η)
    [Fact (-R < R)] (hR : R < T.width) (hD : 2*D < R)
    (ht : T.Represents (supportRegion data σ.factor k H)) (hh : closedStrip T.chart R ⊆ H)
    (hΔ : 0 < Δ) (hα : 0 < α) (hε : 0 < ε) (hcap : 0 < cap)
    (hm : 0 < m) (hgap : m ≤ P.gap/4) (hc : α*C ≤ m/32)
    (hmarg : ∀ p ∈ closedStrip T.chart R, m ≤ constraintMargin data p)
    (htr : ∀ p ∈ closedStrip T.chart R, |traceValue data p| < C)
    (hpr : ∀ z, |traceValue P.actual z| < C) :
    Nonempty (BandedInsertion T P hR k Δ α m C ε cap H) := by
  obtain ⟨W,hw,hW,_,hstep⟩ := h.protected_insertion hs T P hR hD hΔ
  obtain ⟨δ,hδ,hneg,hshield⟩ := hs.fixed_shield ht hw
  have hD₀ := P.scale_pos.trans P.scale_lt
  obtain ⟨r,d,l,u,L,hd,_,hins⟩ := hstep δ hδ cap hcap ε hε m C hm hgap hmarg htr
    (fun p hl hu => P.trace_closed p (by linarith) (by linarith) hl hu hpr)
  obtain ⟨result,hi⟩ := hins L le_rfl
  exact ⟨⟨result,W,δ,r,d,l,u,L,⟨hw,hW⟩,hd,ht,hi,
    hi.search_band hs ht hw hW hδ hneg hh (hshield _ le_rfl),
    hi.band_control ht hW hm hα hc⟩⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
