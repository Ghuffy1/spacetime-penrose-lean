import JSPPenrose.ExitReverseDerivative
import JSPPenrose.ExitStripReverse
import JSPPenrose.TaperedProjection

/-! The full metric is invariant under the strip reflection near the terminal cross-section. -/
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

open ProductCollar

local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)
variable (A : DepthClock J.profile.depth)

namespace TaperedInsertion

omit [T2Space M] in
theorem strip_exit (ht : (J.strip A p).1 = -1) :
    (J.coords p).2 = 1 := by
  have h := (J.tube.normalized_depth J.profile A p).2.2.mp ht
  rw [coords,J.tube.exit_time,h,neg_neg,div_self (J.profile.depth_pos _).ne']

theorem turn_agreement (hp : p ∈ (J.strip A).source) (ht : (J.strip A p).1 = -1) :
    ∀ᶠ q in 𝓝 p, FlipAgreement J.result (stripTurn (J.strip A)) q := by
  let e := J.strip A
  let f := stripTurn e
  have hT : p ∈ J.tube.chart.target := by
    rw [← J.tube.normalized_source J.profile A]
    exact hp
  have hx : turn (e p) ∈ e.target := by rw [turn_fixed ht]; exact e.map_source hp
  have hf : ContinuousAt f p := stripTurn_continuous e hp hx
  have he : Tendsto f (𝓝 p) (𝓝 p) := by
    have hfi : f p = p := stripTurn_fixed e hp ht
    simpa only [ContinuousAt,hfi] using hf
  have hh := J.near_end hT (J.strip_exit A ht)
  have hc := J.tube.turn_exit J.profile A hp ht
  have ht' := e.open_target.eventually_mem hx
  have hm : ContinuousAt (turn ∘ e) p := turn_continuous.continuousAt.comp
    (f:=e) (e.continuousAt hp)
  have hd (q : M) (hq : q ∈ e.source) : MDifferentiableAt (𝓡∂ 3) model J.coords q := by
    apply (J.tube.exit_smooth J.profile).mdifferentiableOn (by simp) |>.mdifferentiableAt
    exact (J.tube.exit J.profile).open_source.mem_nhds (by
      rw [J.tube.exit_source,← J.tube.normalized_source J.profile A]; exact hq)
  filter_upwards [hh,he.eventually hh,e.open_source.eventually_mem hp,hm.eventually ht',
    eventually_eventually_nhds.mpr hc] with q hq hq' hq₁ hq₂ hq₃
  refine ⟨hq.1,fun v w => ?_⟩
  have hs : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) f q :=
    (stripTurn_smooth e (J.tube.normalized_smooth J.profile A)
      (J.tube.normalized_back J.profile A) hq₁ hq₂).mdifferentiableAt (by simp)
  have hv := reverseExit_derivative (hd q hq₁) (hd (f q) (e.map_target hq₂)) hs hq₃
  have hr' := congrArg Prod.fst hq₃.self_of_nhds
  have hr : (J.coords (f q)).1 = (J.coords q).1 := hr'
  change J.result.metric.inner (f q) (mfderiv (𝓡∂ 3) (𝓡∂ 3) f q v)
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) f q w) = _
  rw [hq'.2,hq.2,hv v,hv w,hr]
  simp only [mul_neg,neg_mul,neg_neg]

end TaperedInsertion

end JSPPenrose.FixedProfileJet.ExhaustionData
