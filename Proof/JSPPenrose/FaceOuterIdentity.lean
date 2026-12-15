import JSPPenrose.FaceProtectedBand

/-! The inserted fields equal the original fields locally above the smoothing strip. -/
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

omit [CompactSpace S] [IsManifold (𝓡∂ 3) ∞ M] in
theorem pullback_fields_eq {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] {F G : SmoothInitialData N}
    (A : M → N) (p : M) (hm : F.metric.inner (A p) = G.metric.inner (A p))
    (ht : F.secondFundamentalForm (A p) = G.secondFundamentalForm (A p)) :
    SmoothMetricPullback.form (I := 𝓡∂ 3) (J := 𝓡∂ 3) F.metric A p = SmoothMetricPullback.form (I := 𝓡∂ 3) (J := 𝓡∂ 3) G.metric A p ∧
    SmoothMetricPullback.tensor (I := 𝓡∂ 3) (J := 𝓡∂ 3) F.secondFundamentalForm A p =
      SmoothMetricPullback.tensor (I := 𝓡∂ 3) (J := 𝓡∂ 3) G.secondFundamentalForm A p := by
  let L := mfderiv (𝓡∂ 3) (𝓡∂ 3) A p
  constructor
  · ext v w
    change F.metric.inner (A p) (L v) (L w) = G.metric.inner (A p) (L v) (L w)
    rw [hm]
  ext v w
  change F.secondFundamentalForm (A p) (L v) (L w) = G.secondFundamentalForm (A p) (L v) (L w)
  rw [ht]

theorem FaceInsertion.unchanged (h : FaceInsertion T P ha hb r d l u scale m result)
    (ha' : a < -r) (hb' : r < b)
    (hd : 0 < d) (ho : l < u) (hu : u < 1) (hs : 2/d ≤ scale)
    (hp : 2*d/3 < (T.chart.symm p).1) : SameNear result data p := by
  by_cases hi : p ∈ openStrip T.chart r
  · let A := compactInverse (left:=a) (right:=b) T.chart
    obtain ⟨hin,he⟩ := T.point_inverse ha' hb' (hb'.trans hb) hi
    have hq := T.outer_germ P ha hb hd ho hu hs (A p) (hp.trans_eq he.symm)
    have hc : ContinuousAt A p :=
      (compactInverse_smoothOn T.chart T.backward).continuousOn.continuousAt
        ((inverseStrip_isOpen T.chart).mem_nhds hin)
    have ht := h.inside p hi ((neg_nonpos.mpr (P.depth_pos _).le).trans
      ((by positivity : 0 < 2*d/3).trans hp).le)
    have hg : ∀ᶠ z in 𝓝 p, result.metric.inner z = data.metric.inner z ∧
        result.secondFundamentalForm z = data.secondFundamentalForm z := by
      filter_upwards [hc.eventually hq.metric,hc.eventually hq.tensor,ht,
        (inverseStrip_isOpen T.chart).eventually_mem hin] with z hm hK hz hz'
      have hv := pullback_fields_eq (F:=T.blend P ha hb d l u scale)
        (G:=T.original ha hb) A z hm hK
      have hw := original_pullback_cancellation data T.chart T.forward T.backward
        (T.contains ha hb) z hz'
      exact ⟨hz.1.trans (hv.1.trans hw.1),hz.2.trans (hv.2.trans hw.2)⟩
    exact ⟨hg.mono fun _ hz => hz.1,hg.mono fun _ hz => hz.2⟩
  exact h.outside p hi

end JSPPenrose.FixedProfileJet.ExhaustionData
