import JSPPenrose.CutSectionLift
import JSPPenrose.CutSelected

/-! A strict comparison of scores forces the second filled region to have zero volume. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum WallExterior
open scoped Classical
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {e : AsymptoticEnd X}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace Section
variable (P : Section X)
variable {e' : AsymptoticEnd P.Outside} {a : Set P.Outside}
  {x : X} {y : P.Outside}

attribute [local instance 3000] outsideMeasurable outsideBorel

variable {W : CompactExhaustion X} {Z : CompactExhaustion P.Outside}
    [ConnectedSpace X] [ConnectedSpace P.Outside]
    {hb : ((𝓡∂ 3).boundary X).Nonempty} {hk : ((𝓡∂ 3).boundary P.Outside).Nonempty}
    {t : joint d e W} {s : joint (P.data d) e' Z}
open Moments

open Separation Separation.Area
variable {u : joint d e W}

structure Represents (hb : ((𝓡∂ 3).boundary X).Nonempty) (t : joint d e W) : Prop where
  volume : Joint.region hb t =ᵐ[d.volume] {x | P.f x ≤ 0}
  contact : ∀ x, (𝓡∂ 3).IsInteriorPoint x → P.f x = 0 →
    x ∈ surface d (Joint.region hb t)

theorem no_gain (h : P.Represents hb t)
    (he : Joint.region hb u =ᵐ[d.volume] P.fill (Joint.region hk s))
    (hs : jointScore hb u ≤ jointScore hb t) :
    (P.data d).volume (Joint.region hk s) = 0 := by
  have hle : ∀ᵐ x ∂d.volume,
      flag (Joint.region hb t) x ≤ flag (Joint.region hb u) x := by
    filter_upwards [h.volume,he] with x ht hu
    by_cases hx : x ∈ Joint.region hb t
    · have hx' := hu.mpr (Or.inl (ht.mp hx))
      simp [flag,hx,hx']
    · rw [flag,indicator_of_notMem hx]
      exact (flag_unit _ x).1
  have htu : JointIndex hb t = JointIndex hb u := by
    by_contra hn
    exact (not_lt_of_ge hs) (Index.score_strict (s := JointIndex hb t) (t := JointIndex hb u) hle hn)
  have h₀ : Joint.region hb t = Joint.region hb u := congrArg Index.set htu
  rw [P.volume e' d (Joint.measurable hk s)]
  have ha : ∀ᵐ x ∂d.volume, x ∉ (Subtype.val '' Joint.region hk s) ∩ {x | 0 < P.f x} := by
    filter_upwards [h.volume,he] with x ht hu
    rintro ⟨hx,hp⟩
    apply (not_le_of_gt (show 0 < P.f x from hp))
    apply ht.mp
    rw [h₀]
    exact hu.mpr (Or.inr hx)
  simp only [ae_iff,not_not] at ha
  exact ha

end Section
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
