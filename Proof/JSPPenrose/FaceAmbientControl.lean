import JSPPenrose.FaceBlendControl

/-! Transferring the quantitative estimates to their ambient points in both halves of the tube. -/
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

structure FaceBounds (T : FaceTube X) (P : FaceProfile X σ D η)
    (r C ε : ℝ) (result : SmoothInitialData M) : Prop where
  trace : ∀ p ∈ openStrip T.chart r,
    -P.depth (T.chart.symm p).2 ≤ (T.chart.symm p).1 → |traceValue result p| < C
  metric : ∀ p ∈ openStrip T.chart r, 0 ≤ (T.chart.symm p).1 → ∀ v : SpatialTangent p,
    |result.metric.inner p v v - data.metric.inner p v v| ≤ ε * data.metric.inner p v v

omit [CompactSpace S] in
theorem FaceTube.point_inverse (T : FaceTube X)
    (ha' : a < -r) (hb' : r < b) (hw : r < T.width)
    (h : p ∈ openStrip T.chart r) :
    p ∈ inverseStrip (left := a) (right := b) T.chart ∧
    compactTime (compactInverse (left := a) (right := b) T.chart p) = (T.chart.symm p).1 := by
  have q := (mem_openStrip_iff T.chart T.width r T.source hw.le p).mp h
  have x := ha'.trans q.2.1
  have y := q.2.2.trans hb'
  refine ⟨⟨q.1,x,y⟩,?_⟩
  change ((projIcc a b (Fact.out : a < b).le (T.chart.symm p).1 : Icc a b) : ℝ) = _
  rw [projIcc_of_mem (Fact.out : a < b).le ⟨x.le,y.le⟩]

theorem FaceInsertion.control (h : FaceInsertion T P ha hb r d l u scale m result)
    (ha' : a < -r) (hb' : r < b)
    (hc : ExteriorBlendBound T P ha hb d l u scale C ε) :
    FaceBounds T P r C ε result := by
  let f := compactInverse (left := a) (right := b) T.chart
  let W := T.blend P ha hb d l u scale
  constructor
  · intro p hp hret
    have ht := (T.point_inverse ha' hb' (hb'.trans hb) hp).2
    have hg := (h.inside p hp hret).self_of_nhds
    rw [trace_pullback result W f p hg.1 hg.2]
    apply hc.trace
    change -P.depth (T.chart.symm p).2 ≤ compactTime (compactInverse T.chart p)
    rw [ht]
    exact hret
  intro p hp hs v
  have hin := T.point_inverse ha' hb' (hb'.trans hb) hp
  have hret := (neg_nonpos.mpr (P.depth_pos (T.chart.symm p).2).le).trans hs
  have hg := (h.inside p hp hret).self_of_nhds
  have hcancel := original_pullback_cancellation data T.chart T.forward T.backward
    (T.contains ha hb) p hin.1
  rw [hg.1,← hcancel.1]
  exact hc.metric (f p) (hs.trans_eq hin.2.symm) (mfderiv (𝓡∂ 3) (𝓡∂ 3) f p v)

end JSPPenrose.FixedProfileJet.ExhaustionData
