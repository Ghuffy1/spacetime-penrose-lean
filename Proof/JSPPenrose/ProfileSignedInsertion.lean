import JSPPenrose.ProfileTraceRetained

/-! Control of the signed trace passes through the transition using only both traces at zero and the absolute bound on the original side. -/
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

attribute [local instance] faceProfileInterval faceProfileAtlas faceProfileSmooth
theorem FaceTube.signed_cap (T : FaceTube X) (P : FaceProfile X σ D η)
    (ha : -T.width < a) (hb : b < T.width)
    (ha' : a < -D) (hb₀ : 0 < b)
    (ht : ∀ z, X.nullExpansion σ z < 0)
    (hF : ∀ p : S × Icc a b, 0 ≤ compactTime p → |traceValue data (compactMap T.chart p)| < C)
    (hG : ∀ p, σ.factor * traceValue P.actual p ≤ C)
    (hG₀ : ∀ p : S × Icc (0:ℝ) 1, p.2.val = 0 → |traceValue P.actual p| < C) :
    ∃ L > (0:ℝ), ∀ d l u scale : ℝ, 0 < d → 1/2 < l → l < u → u < 1 → L ≤ scale →
      ∀ p : S × Icc a b, -P.depth p.1 ≤ compactTime p →
        σ.factor * traceValue (T.blend P ha hb d l u scale) p ≤ C := by
  have ha₀ := ha'.trans (neg_lt_zero.mpr (P.scale_pos.trans P.scale_lt))
  let K := {p : S × Icc a b | 0 ≤ compactTime p}
  have hK : IsCompact K :=
    (isClosed_le continuous_const compactTime_smooth.continuous).isCompact
  have hp : ∀ p ∈ K, 0 ≤ compactTime p := fun _ hp => hp
  have he := fun p (_ : p ∈ K) => T.seam_metric P ha hb ha₀ hb₀ ht p
  have hf (p : S × Icc a b) (hpk : p ∈ K) : |traceValue (T.original ha hb) p| < C := by
    rw [trace_pullback (T.original ha hb) data (compactMap T.chart) p rfl rfl]
    exact hF p hpk
  have hg (p : S × Icc a b) (_ : p ∈ K) (h : compactTime p = 0) :
      |traceValue P.outward p| < C := by
    rw [P.trace_retained p ha' hb₀ ((neg_nonpos.mpr (P.depth_pos p.1).le).trans h.ge) h.le]
    exact hG₀ _ (P.toNative_zero p h)
  obtain ⟨L,hL,htr⟩ := trace_control (T.original ha hb) P.outward hK compactTime_smooth hp he hf hg
  refine ⟨L,hL,?_⟩
  intro d l u scale hd hl ho hu hs p hret
  rcases le_total (compactTime p) 0 with h|h
  · have hm := T.inner_germ P ha hb hd hl ho (hL.trans_le hs) p h
    rw [trace_local _ _ _ hm.metric.self_of_nhds hm.tensor.self_of_nhds,
      P.trace_retained p ha' hb₀ hret h]
    exact hG _
  refine (le_abs_self _).trans ?_
  rw [abs_mul,show |σ.factor| = 1 by cases σ <;> norm_num [HorizonSign.factor],one_mul]
  exact (htr _ _ _ _ _ ho hu hs p h).le

theorem FaceInsertion.signed_cap (h : FaceInsertion T P ha hb r d l u scale m result)
    (ha' : a < -r) (hb' : r < b)
    (hc : ∀ p : S × Icc a b, -P.depth p.1 ≤ compactTime p →
        σ.factor * traceValue (T.blend P ha hb d l u scale) p ≤ C)
    (hp : p ∈ openStrip T.chart r)
    (hret : -P.depth (T.chart.symm p).2 ≤ (T.chart.symm p).1) :
    σ.factor * traceValue result p ≤ C := by
  let f := compactInverse (left := a) (right := b) T.chart
  let V := T.blend P ha hb d l u scale
  have ht := (T.point_inverse ha' hb' (hb'.trans hb) hp).2
  have hg := (h.inside p hp hret).self_of_nhds
  rw [trace_pullback result V f p hg.1 hg.2]
  apply hc
  change -P.depth (T.chart.symm p).2 ≤ compactTime (compactInverse T.chart p)
  rw [ht]
  exact hret

end JSPPenrose.FixedProfileJet.ExhaustionData
