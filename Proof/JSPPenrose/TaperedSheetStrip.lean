import JSPPenrose.TaperedShortStrip
import JSPPenrose.SheetStrip

/-! Realizing the strip, including the terminal reflection and the two metric inequalities. -/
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
    {H : Set M} {μ : ℝ}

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

include A in
theorem sheet_strip {κ L₀ : ℝ} (h : StripAccuracy L₀ κ η ε) :
    Nonempty (SheetStrip data J.result J.shift.region (supportRegion data σ.factor k H)
      (closedStrip T.chart R) L₀ κ S) := by
  obtain ⟨w,hw₀,hw₁,hg⟩ := J.positive_width A h
  have hw₂ := hw₁.trans_lt J.shift.localData.width.2
  have hR := J.strip_size.2
  refine ⟨⟨J.shortStrip A,w,(fun z v => κ^2 * Y.inducedMetric data z v v),hw₀,?_,
    fun _ hp => J.short_location A hp,?_,?_,?_,
    fun _ hp => J.short_region A hp,fun _ hp => J.short_trapped A hp,
    fun _ hp => J.short_cover A hp.1 hp.2,?_,?_,?_⟩⟩
  · exact fun x hx => J.short_box A ⟨by linarith only [hx.1.1,hw₂],
      by linarith only [hx.1.2,hw₂,hw₀,hR]⟩
  · intro z hz
    rw [J.short_source A] at hz
    exact T.interior hz.1
  · exact (J.tube.normalized_smooth J.profile A).mono (fun _ hz => hz.1)
  · exact (J.tube.normalized_back J.profile A).mono (fun _ hz => hz.1)
  · exact fun _ hz ht => J.turn_agreement A hz.1 ht
  · intro x hx v
    exact J.attached_estimate A h
      (J.tube.normalized_target J.profile A hR hw
        ⟨by linarith only [hx.1,hw₂,hw₀],by linarith only [hx.2,hR,hw₂,hw₀]⟩) hx v
  intro x hx v
  have hv := hg x hx v
  simp only [mul_add] at hv
  exact hv

end TaperedInsertion

end JSPPenrose.FixedProfileJet.ExhaustionData
