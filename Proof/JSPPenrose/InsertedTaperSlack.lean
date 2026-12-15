import JSPPenrose.InsertedWindowScale

/-! The strict trace budget holds through the terminal face of the tapered insertion, including the endpoint where the translated field has been removed. -/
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

open ProductCollar
variable {R β α : ℝ} {V : Set M}
set_option maxHeartbeats 540000

variable [Fact (-R < R)] {hR : R < T.width} {δ : ℝ}

variable (I : SignedInsertion T P hR k W Δ δ m C ε r d l u scale result)


variable [T2Space M] {B₀ a₀ : ℝ}

omit [T2Space M] in
theorem trace_of_zero_at (hz : result.secondFundamentalForm p = 0) : traceValue result p = 0 := by
  have he := result.affineSecondFundamental_trace 0 0 p
  simp only [SmoothInitialData.intrinsicTrace,SmoothInitialData.affineSecondFundamental,
    zero_mul,mul_zero,add_zero] at he
  unfold traceValue SmoothInitialData.intrinsicTrace
  rw [hz]
  refine Eq.trans ?_ he
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨result.metric.toRiemannianMetric⟩
  apply congrArg MetricContraction.trace
  ext v w
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,zero_mul,add_zero,zero_apply]

namespace SignedInsertion

def taper (I : SignedInsertion T P hR k W Δ δ m C ε r d l u scale result)
    (β B₀ : ℝ) : SmoothInitialData M :=
  taperedData result σ β (T.window_smooth P hR (I.size.1.trans I.size.2))
    (T.weight_smooth P B₀ hR (I.size.1.trans I.size.2))

theorem taper_metric (β B₀ : ℝ) (v : SpatialTangent p) :
    result.metric.inner p v v ≤ (I.taper β B₀).metric.inner p v v :=
  taperedData.le _ _ v

theorem taper_one (β B₀ : ℝ) (h : T.exitWindow P =ᶠ[𝓝 p] fun _ => 1) :
    SameNear (I.taper β B₀) (translateData result σ β) p :=
  taperedData.one _ _ h

theorem taper_end (β B₀ : ℝ) (hp : p ∈ T.chart.target) (ht : (T.exit P p).2 = 1) :
    SameNear (I.taper β B₀) result p :=
  taperedData.zero _ _ (T.window_end P hp ht)

theorem taper_slack (hm : 0 < m) (hβ : β ∈ Icc (0:ℝ) 1)
    (ha₀ : a₀ ∈ Icc (0:ℝ) ((m/8)/4))
    (hbig : ∀ z : S, 4 ≤ m/8 * (B₀ * P.exitLapse z))
    (hp : p ∈ T.band P W) (hs : TraceSlack (translateData result σ β) a₀ p) :
    TraceSlack (I.taper β B₀) a₀ p := by
  have ht : (T.exit P p).2 ≤ 1 := by
    rw [T.exit_time, div_le_iff₀ (P.depth_pos _)]
    linarith only [hp.2.1]
  by_cases he : (T.exit P p).2 ≤ 7/8
  · exact hs.transfer (I.taper_one β B₀ (T.window_early P hp.1 he))
  have hi : (T.exit P p).2 ∈ Ioc (7/8 : ℝ) 1 := ⟨lt_of_not_ge he,ht⟩
  have hr := (T.exit_strip P (I.size.2.trans hR) I.size.1 hp.1 ⟨hi.1.le,ht.trans (by norm_num)⟩).1
  have hbase : m/8 ≤ constraintMargin result p := by
    linarith only [I.insertion.margin p hr hp.2.1]
  rcases ht.eq_or_lt with ht'|ht'
  · apply TraceSlack.transfer _ (I.taper_end β B₀ hp.1 ht')
    unfold TraceSlack
    rw [trace_of_zero_at (I.exit_fields hp.1 hi).1,abs_zero,mul_zero]
    exact (by positivity : 0 < m/8).trans_le hbase
  have h': p ∈ I.terminalChart.chart.source := (T.exitPart_mem P).mpr ⟨hp.1,hi.1,ht'⟩
  unfold taper
  apply (I.window_fits B₀).slack _ _ h' (T.interior hp.1) (by positivity) hbase _ hβ ha₀
  rw [T.weight_target P B₀ hp.1 ⟨hi.1.le,ht⟩]
  exact hbig _
end SignedInsertion

end JSPPenrose.FixedProfileJet.ExhaustionData
