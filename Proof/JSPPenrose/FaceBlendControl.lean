import JSPPenrose.FaceSeamMetricIdentity

/-! Control of the trace and of every quadratic form on the closed positive strip. The negative strip is exactly the input collar. -/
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

variable (T : FaceTube X) (P : FaceProfile X σ D η)
    {d l u scale m : ℝ} (ha : -T.width < a) (hb : b < T.width)

variable {ε C : ℝ}

structure ExteriorBlendBound (T : FaceTube X) (P : FaceProfile X σ D η)
    (ha : -T.width < a) (hb : b < T.width) (d l u scale C ε : ℝ) : Prop where
  trace : ∀ p : S × Icc a b, -P.depth p.1 ≤ compactTime p →
    |traceValue (T.blend P ha hb d l u scale) p| < C
  metric : ∀ p : S × Icc a b, 0 ≤ compactTime p → ∀ v : SpatialTangent p,
    |(T.blend P ha hb d l u scale).metric.inner p v v - (T.original ha hb).metric.inner p v v| ≤
      ε * (T.original ha hb).metric.inner p v v

theorem FaceTube.blend_control (ha₀ : a < 0) (hb₀ : 0 < b)
    (ht : ∀ z, X.nullExpansion σ z < 0)
    (hF : ∀ p : S × Icc a b, 0 ≤ compactTime p → |traceValue data (compactMap T.chart p)| < C)
    (hG : ∀ p : S × Icc a b, -P.depth p.1 ≤ compactTime p → compactTime p ≤ 0 →
      |traceValue P.outward p| < C)
    (hε : 0 < ε) :
    ∃ L > (0:ℝ), ∀ d l u scale : ℝ, 0 < d → 1/2 < l → l < u → u < 1 → L ≤ scale →
      ExteriorBlendBound T P ha hb d l u scale C ε := by
  let K := {p : S × Icc a b | 0 ≤ compactTime p}
  have hK : IsCompact K :=
    (isClosed_le continuous_const compactTime_smooth.continuous).isCompact
  have hp : ∀ p ∈ K, 0 ≤ compactTime p := fun _ hp => hp
  have he := fun p (_ : p ∈ K) => T.seam_metric P ha hb ha₀ hb₀ ht p
  have hf (p : S × Icc a b) (hpk : p ∈ K) : |traceValue (T.original ha hb) p| < C := by
    rw [trace_pullback (T.original ha hb) data (compactMap T.chart) p rfl rfl]
    exact hF p hpk
  have hg (p : S × Icc a b) (_ : p ∈ K) (h : compactTime p = 0) : |traceValue P.outward p| < C :=
    hG p (h.symm ▸ (neg_nonpos.mpr (P.depth_pos p.1).le)) h.le
  obtain ⟨L,hL,htr⟩ := trace_control (T.original ha hb) P.outward hK compactTime_smooth hp he hf hg
  obtain ⟨L',_,hmt⟩ := metric_control (T.original ha hb) P.outward hK compactTime_smooth hp he hε
  refine ⟨max L L',hL.trans_le (le_max_left _ _),?_⟩
  intro d l u scale hd hl ho hu hs
  obtain ⟨hs₁,hs₂⟩ := max_le_iff.mp hs
  refine ⟨?_,hmt (d/3) (2*d/3) l u scale ho hu hs₂⟩
  intro p hret
  rcases le_total (compactTime p) 0 with h|h
  · have hm := T.inner_germ P ha hb hd hl ho (hL.trans_le hs₁) p h
    rw [trace_local _ _ _ hm.metric.self_of_nhds hm.tensor.self_of_nhds]
    exact hG p hret h
  exact htr _ _ _ _ _ ho hu hs₁ p h

end JSPPenrose.FixedProfileJet.ExhaustionData
