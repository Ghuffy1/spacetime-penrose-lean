import JSPPenrose.SearchTaperedInsertion
import JSPPenrose.CommonPatchRetained

/-! The complete tapered insertion keeps the original threshold and band, pays the full trace cost and vanishes at the terminal slice. -/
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

variable [T2Space M]
variable (J : TaperedInsertion T σ D η hw k Δ a₀ m ε cap H)

namespace TaperedInsertion

def result := J.shift.localData.signed.taper (-J.shift.r) J.B₀

theorem slack (hp : p ∈ J.shift.collar) : TraceSlack J.result a₀ p :=
  J.shift.localData.signed.taper_slack J.margin J.range J.cost J.large hp (J.shift.slack p hp)

theorem metric_lower (p : M) (v : SpatialTangent p) :
    J.shift.localData.result.metric.inner p v v ≤ J.result.metric.inner p v v :=
  J.shift.localData.signed.taper_metric _ _ v

theorem off (hp : p ∉ closedStrip T.chart R) : SameNear J.result data p := by
  have hi := J.shift.localData.signed
  apply sameNear_trans _ (J.shift.off hp)
  exact hi.taper_one _ _ ((T.translate σ J.shift.r).window_off J.shift.P hw
    (hi.size.1.trans hi.size.2) hp)

omit [T2Space M] in
theorem represents : (T.translate σ J.shift.r).Represents (supportRegion data σ.factor k H) := by
  have h := J.shift.localData.represents
  rw [translateData.region] at h
  exact h

theorem off_trapped (hp : p ∉ supportRegion data σ.factor k H) :
    SameNear J.result J.shift.result p := by
  have hi := J.shift.localData.signed
  exact hi.taper_one _ _ ((T.translate σ J.shift.r).window_exterior J.shift.P hw
    (hi.size.1.trans hi.size.2) J.represents hp)

theorem metric (hp : p ∈ J.shift.collar) (he : p ∉ supportRegion data σ.factor k H) :
    FormError data J.result ε p := by
  intro v
  rw [(J.off_trapped he).metric.self_of_nhds]
  exact J.shift.metric hp he v

theorem terminal (hp : p ∈ T.chart.target)
    (ht : ((T.translate σ J.shift.r).exit J.shift.P p).2 = 1) :
    J.result.secondFundamentalForm p = 0 ∧
    SameNear J.result J.shift.localData.result p := by
  have h := J.shift.localData.signed.taper_end (-J.shift.r) J.B₀ hp ht
  have ht' := J.shift.localData.signed.exit_fields hp (show
    ((T.translate σ J.shift.r).exit J.shift.P p).2 ∈ Ioc (7/8:ℝ) 1 by rw [ht]; norm_num)
  exact ⟨h.tensor.self_of_nhds.trans ht'.1,h⟩

theorem band : SearchBand data J.result σ.factor k Δ J.shift.localData.δ H
    J.shift.region J.shift.collar J.shift.retained J.shift.rim := by
  have h := J.shift.band
  refine { h with leaves := ?_, unchanged := ?_ }
  · have he := J.shift.localData.signed.taper_leaves J.B₀ J.range.1
      J.shift.localData.width.1.le J.shift.localData.width.2 J.shift.localData.band.negative
      J.width J.outer (Ω:=J.shift.region) (fun p hp =>
        (J.represents.sheet_iff hp.2.1).mp hp.1)
    rw [show k-J.shift.r- -J.shift.r = k by ring] at he
    exact he
  intro p hp
  exact sameNear_trans (J.off_trapped (h.exterior hp)) (h.unchanged p hp)

end TaperedInsertion

end JSPPenrose.FixedProfileJet.ExhaustionData
