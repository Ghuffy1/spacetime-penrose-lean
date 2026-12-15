import JSPPenrose.BandTraceControl

/-! Strict margin, trace allowance and metric control for a signed insertion on its closed band. -/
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

theorem SignedInsertion.band_control [Fact (-R < R)] {hR : R < T.width}
    (h : SignedInsertion T P hR k W Δ δ m C ε r d l u scale result)
    (ht : T.Represents (supportRegion data σ.factor k H))
    (hW : W < D) (hm : 0 < m) {α : ℝ} (ha : 0 < α) (hc : α*C ≤ m/32) :
    BandControl data result σ.factor k α ε H (T.band P W) (closedStrip T.chart R) := by
  obtain ⟨hDr,hrR⟩ := h.size
  have hD₀ := P.scale_pos.trans P.scale_lt
  have hsub : T.band P W ⊆ openStrip T.chart r :=
    fun _ hp => FaceTube.band_open (hrR.trans hR) (by linarith) (by linarith) hp
  have hs : openStrip T.chart r ⊆ closedStrip T.chart R := by
    apply image_mono
    exact prod_mono (fun _ hz => ⟨(neg_lt_neg hrR).le.trans hz.1.le,hz.2.le.trans hrR.le⟩)
      (Subset.refl _)
  refine ⟨closedStrip_isCompact T.chart T.width R T.source hR,hsub.trans hs,
    fun p hp => h.insertion.outside p (fun hx => hp (hs hx)),?_,?_⟩
  · intro p hp
    exact ⟨(by positivity : (0:ℝ) < (m/2)/4).trans_le
        (h.insertion.margin p (hsub hp) hp.2.1),h.allowance α ha hc p (hsub hp) hp.2.1⟩
  intro p hp hx
  exact h.bounds.metric p (hsub hp) (lt_of_not_ge (fun hv => hx ((ht.side _ hp.1).mpr hv))).le

end JSPPenrose.FixedProfileJet.ExhaustionData
