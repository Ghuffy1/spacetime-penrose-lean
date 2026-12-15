import JSPPenrose.TubeStripComparison

/-! On the original side, the normalized chart is unchanged and the taper retains the local quadratic form comparison. -/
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

variable {κ x₀ : ℝ} {x : ℝ × S}

namespace TaperedInsertion

omit [T2Space M] in
theorem strip_positive (hx : 0 ≤ x.1) :
    ((J.strip A).symm : ℝ × S → M) =ᶠ[𝓝 x] T.chart := by
  have hh : (A.chart.symm : ℝ × S → ℝ × S) =ᶠ[𝓝 x] id := A.inv_outer_near x.2 hx
  filter_upwards [hh] with z hz
  exact congrArg T.chart hz

omit [T2Space M] in
theorem pos_collar (hx : x.1 ∈ Ioc (0:ℝ) J.shift.localData.W) :
    T.chart x ∈ J.shift.collar ∧ T.chart x ∉ supportRegion data σ.factor k H := by
  have hd := J.shift.localData.width.2
  have hr : 2*D < R := J.shift.localData.signed.size.1.trans J.shift.localData.signed.size.2
  have h' : x ∈ T.chart.source := by
    rw [T.source]
    exact ⟨⟨by linarith [hx.1,hx.2,hw],by linarith [hx.1,hx.2,hw]⟩,mem_univ _⟩
  have hu : T.chart x ∈ T.chart.target := T.chart.map_source h'
  have he : T.chart.symm (T.chart x) = x := T.chart.left_inv h'
  constructor
  · change T.chart x ∈ T.chart.target ∧
      -J.profile.depth (T.chart.symm (T.chart x)).2 ≤ (T.chart.symm (T.chart x)).1 ∧ _
    change _ ∧ _ ∧ (T.chart.symm (T.chart x)).1 ≤ _
    rw [he]
    exact ⟨hu,(neg_nonpos.mpr (J.profile.depth_pos _).le).trans hx.1.le,hx.2⟩
  intro h
  have hz : (T.chart.symm (T.chart x)).1 ≤ 0 := (J.represents.side _ hu).mp h
  rw [he] at hz
  exact hx.1.not_ge hz

theorem pos_metric (hx : x.1 ∈ Ioc (0:ℝ) J.shift.localData.W) (v : ℝ × SurfacePoint) :
    (1-ε) * stripNorm data T.chart x v ^ 2 ≤
      stripNorm J.result (J.strip A).symm x v ^ 2 := by
  rw [stripNorm_local (J.strip_positive A hx.1.le)]
  obtain ⟨hp,he⟩ := J.pos_collar hx
  have h := (abs_le.mp (J.metric hp he (mfderiv 𝓟₃ (𝓡∂ 3) T.chart x v))).1
  unfold stripNorm
  rw [data.tangentNorm_sq,J.result.tangentNorm_sq]
  linarith only [h]
end TaperedInsertion

end JSPPenrose.FixedProfileJet.ExhaustionData
