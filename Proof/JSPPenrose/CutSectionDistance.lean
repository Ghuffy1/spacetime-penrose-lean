import JSPPenrose.CutSectionTransport
import JSPPenrose.CutSectionVolume

/-! Filling preserves local L¹ distance on any compact window, including across the old and new boundaries. -/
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
open scoped symmDiff

theorem flag_cost (D : SmoothInitialData X) {A B K : Set X}
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    (∫ x in K, |flag A x - flag B x| ∂D.volume) = D.volume.real ((A ∆ B) ∩ K) := by
  have h : (fun x => |flag A x - flag B x|) =
      (A ∆ B).indicator (fun _ => (1:ℝ)) := by
    ext x
    by_cases h : x ∈ A <;> by_cases k : x ∈ B <;> simp [flag,h,k,Set.indicator,Set.mem_symmDiff]
  rw [h,integral_indicator (ha.symmDiff hb),Measure.restrict_restrict (ha.symmDiff hb),
    setIntegral_const,smul_eq_mul,mul_one]

theorem meas_fill (ha : MeasurableSet a) : MeasurableSet (P.fill a) :=
  (isClosed_le P.smooth.continuous continuous_const).measurableSet.union (P.me.measurableSet_image.mpr ha)

theorem change_set (a b : Set P.Outside) (K : Set X) :
    (P.fill a ∆ P.fill b) ∩ K =
    (Subtype.val '' ((a ∆ b) ∩ (Subtype.val ⁻¹' K))) ∩ {x | 0 < P.f x} := by
  ext x
  by_cases hx : 0 < P.f x
  · let y : P.Outside := ⟨x,hx.le⟩
    change y.val ∈ _ ↔ y.val ∈ _
    simp only [mem_inter_iff,mem_symmDiff,P.filled (y := y) a hx,P.filled (y := y) b hx,
      Subtype.val_injective.mem_set_image,mem_preimage,mem_setOf_eq,show 0 < P.f y.val from hx,and_true]
  · have ha : x ∈ P.fill a := Or.inl (le_of_not_gt hx)
    have hb : x ∈ P.fill b := Or.inl (le_of_not_gt hx)
    simp [mem_symmDiff,ha,hb,hx]

theorem local_cost (d : SmoothInitialData X) (e' : AsymptoticEnd P.Outside)
    {b : Set P.Outside} {K : Set X} (ha : MeasurableSet a) (hb : MeasurableSet b)
    (hK : MeasurableSet K) :
    (∫ x in K, |flag (P.fill a) x - flag (P.fill b) x| ∂d.volume) =
      ∫ y in Subtype.val ⁻¹' K, |flag a y - flag b y| ∂(P.data d).volume := by
  rw [flag_cost d (P.meas_fill ha) (P.meas_fill hb), flag_cost (P.data d) ha hb,
    measureReal_def,measureReal_def,P.volume e' d
      ((ha.symmDiff hb).inter (hK.preimage P.me.measurable)),P.change_set]

end Section
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
