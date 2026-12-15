import JSPPenrose.FaceBlendGerms
import JSPPenrose.VariableRetainedTransplant

/-! Combining the three margin estimates on the domain of the height graph. -/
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

variable [Nonempty S]

theorem FaceTube.blend_margin (hd : 0 < d) (hl : 1/2 < l) (ho : l < u)
    (hu : u < 1) (hs : 2/d ≤ scale)
    (hm : 0 < m) (hnative : m ≤ P.gap/4)
    (hbase : ∀ p : S × Icc a b, m ≤ constraintMargin data (compactMap T.chart p))
    (hseam : ∀ p : S × Icc a b, compactTime p ∈ Icc (-d) d →
      (m/2)/4 < constraintMargin (T.blend P ha hb d l u scale) p)
    (p : S × Icc a b) (ha' : a < compactTime p) (hb' : compactTime p < b)
    (hdepth : -P.depth p.1 ≤ compactTime p) :
    (m/2)/4 ≤ constraintMargin (T.blend P ha hb d l u scale) p := by
  have hm' : (m/2)/4 ≤ m := by linarith
  by_cases hin : compactTime p ≤ 0
  · have hpos := (div_pos (by norm_num : (0:ℝ) < 2) hd).trans_le hs
    rw [margin_congr (T.inner_germ P ha hb hd hl ho hpos p hin)]
    exact hm'.trans (hnative.trans (P.retained p ha' hb' hdepth hin))
  by_cases hout : 2*d/3 < compactTime p
  · rw [margin_congr (T.outer_germ P ha hb hd ho hu hs p hout),T.original_margin ha hb p ha' hb']
    exact hm'.trans (hbase p)
  exact (hseam p ⟨by linarith only [hin,hd], by linarith only [hout,hd]⟩).le

structure FaceInsertion (T : FaceTube X) (P : FaceProfile X σ D η)
    (ha : -T.width < a) (hb : b < T.width) (r d l u scale m : ℝ)
    (result : SmoothInitialData M) : Prop where
  margin : ∀ point ∈ openStrip T.chart r,
    -P.depth (T.chart.symm point).2 ≤ (T.chart.symm point).1 →
      (m/2)/4 ≤ constraintMargin result point
  outside : ∀ point ∉ openStrip T.chart r, SameNear result data point
  inside : ∀ point ∈ openStrip T.chart r,
    -P.depth (T.chart.symm point).2 ≤ (T.chart.symm point).1 →
    ∀ᶠ z in 𝓝 point,
      result.metric.inner z =
        SmoothMetricPullback.form (T.blend P ha hb d l u scale).metric
          (compactInverse (left := a) (right := b) T.chart) z ∧
      result.secondFundamentalForm z =
        SmoothMetricPullback.tensor (T.blend P ha hb d l u scale).secondFundamentalForm
          (compactInverse (left := a) (right := b) T.chart) z

end JSPPenrose.FixedProfileJet.ExhaustionData
