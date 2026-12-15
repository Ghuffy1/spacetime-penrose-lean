import JSPPenrose.BandTraceTranslation

/-! Restoring the trace term gives strictly positive energy after paying the full absolute trace cost on the band. -/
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



variable {β L a₀ : ℝ} [Fact (-R < R)] {hw : R < T.width}
    {I : BandedInsertion T P hw k Δ α m C ε cap H}

theorem BandedInsertion.margin_lower (I : BandedInsertion T P hw k Δ α m C ε cap H)
    (hp : p ∈ T.band P I.W) :
    (m/2)/4 ≤ constraintMargin I.result p := by
  obtain ⟨hDr,hrR⟩ := I.signed.size
  have hd := P.scale_pos.trans P.scale_lt
  have hW := I.width.2
  exact I.signed.insertion.margin p
    (FaceTube.band_open (hrR.trans hw) (by linarith) (by linarith) hp) hp.2.1

theorem BandedInsertion.restore (I : BandedInsertion T P hw k Δ (a₀-β) m C ε cap H)
    (hL : 0 ≤ L) (hβ : 0 ≤ β) (hba : β ≤ a₀) (ha : a₀ ≤ 1)
    (hm : 0 < m) (hsmall : a₀*(L+1) ≤ m/64)
    (htr : ∀ p ∈ T.band P I.W, σ.factor * traceValue I.result p ≤ L)
    (hp : p ∈ T.band P I.W) :
    a₀ * |traceValue (translateData I.result σ β) p| + m/32 ≤
      constraintMargin (translateData I.result σ β) p :=
  translateData.slack σ hL hβ hba ha hm hsmall (I.margin_lower hp)
    (I.control.margin p hp).2 (htr p hp)

theorem BandedInsertion.slack (I : BandedInsertion T P hw k Δ (a₀-β) m C ε cap H)
    (hL : 0 ≤ L) (hβ : 0 ≤ β) (hba : β ≤ a₀) (ha : a₀ ≤ 1)
    (hm : 0 < m) (hsmall : a₀*(L+1) ≤ m/64)
    (htr : ∀ p ∈ T.band P I.W, σ.factor * traceValue I.result p ≤ L)
    (hp : p ∈ T.band P I.W) :
    TraceSlack (translateData I.result σ β) a₀ p :=
  (lt_add_of_pos_right _ (by positivity : 0 < m/32)).trans_le
    (I.restore hL hβ hba ha hm hsmall htr hp)

end JSPPenrose.FixedProfileJet.ExhaustionData
