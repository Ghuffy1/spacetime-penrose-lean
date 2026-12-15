import JSPPenrose.StripAccuracy
import JSPPenrose.TaperedPositiveLengths

/-! The same metric budget controls attached horizontal lengths and the original-side product form, with a common radial scaling. -/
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

variable {κ L₀ ρ : ℝ}

namespace TaperedInsertion

theorem attached_estimate (h : StripAccuracy L₀ κ η ε)
    {x : ℝ × S} (hx : x ∈ (J.strip A).target) (ht : x.1 ∈ Icc (-1:ℝ) 0)
    (v : ℝ × SurfacePoint) :
    κ^2 * Y.inducedMetric data x.2 v.2 v.2 ≤
      L₀^2 * stripNorm J.result (J.strip A).symm x v ^ 2 := by
  apply h.left _ (J.projection A hx ht v)
  by_cases hv : v.2 = 0
  · simp [hv]
  exact (Y.inducedMetric_pos data _ _ hv).le

theorem original_estimate (h : StripAccuracy L₀ κ η ε) (hc : T.Compared κ ρ)
    {x : ℝ × S} (hx : x.1 ∈ Ioc (0:ℝ) (min ρ J.shift.localData.W)) (v : ℝ × SurfacePoint) :
    let g := v.1^2 + Y.inducedMetric data x.2 v.2 v.2
    stripNorm data (J.strip A).symm x v ^ 2 ≤ κ^2 * g ∧
    κ^2 * g ≤ L₀^2 * stripNorm J.result (J.strip A).symm x v ^ 2 := by
  have he := hc x (by rw [abs_of_pos hx.1]; exact hx.2.trans (min_le_left _ _)) v
  constructor
  · rw [stripNorm_local (J.strip_positive A hx.1.le)]
    exact he.2
  exact h.right (sq_nonneg _) he.1 (J.pos_metric A ⟨hx.1,hx.2.trans (min_le_right _ _)⟩ v)

theorem positive_width (h : StripAccuracy L₀ κ η ε) :
    ∃ w > (0:ℝ), w ≤ J.shift.localData.W ∧
      ∀ x : ℝ × S, x.1 ∈ Ioc (0:ℝ) w → ∀ v : ℝ × SurfacePoint,
        let g := v.1^2 + Y.inducedMetric data x.2 v.2 v.2
        stripNorm data (J.strip A).symm x v ^ 2 ≤ κ^2 * g ∧
        κ^2 * g ≤ L₀^2 * stripNorm J.result (J.strip A).symm x v ^ 2 := by
  obtain ⟨ρ,hρ,_,hc⟩ := T.compare_strip h.scale
  exact ⟨min ρ J.shift.localData.W,lt_min hρ J.shift.localData.width.1,min_le_right _ _,
    fun _ hx v => J.original_estimate A h hc hx v⟩

end TaperedInsertion

end JSPPenrose.FixedProfileJet.ExhaustionData
