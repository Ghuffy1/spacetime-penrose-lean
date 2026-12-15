import JSPPenrose.CutJointRegion

/-! A volume record determines its represented filled set up to a null set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped Classical
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {e : AsymptoticEnd X}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {A B : Set X} {W : CompactExhaustion X}

theorem record_ae (W : CompactExhaustion X)
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (he : record d W A ha = record d W B hb) : A =ᵐ[d.volume] B := by
  have h (n : ℕ) : ∀ᵐ x ∂d.volume, x ∈ W n → (x ∈ A ↔ x ∈ B) := by
    rw [← ae_restrict_iff' (W.isCompact n).measurableSet]
    have hA : (record d W A ha n : X → ℝ) =ᵐ[d.volume.restrict (W n)] flag A :=
      (integrable_flag d (W.isCompact n) ha).coeFn_toL1
    have hB : (record d W B hb n : X → ℝ) =ᵐ[d.volume.restrict (W n)] flag B :=
      (integrable_flag d (W.isCompact n) hb).coeFn_toL1
    rw [he] at hA
    filter_upwards [hA.symm.trans hB] with x hx
    by_cases h : x ∈ A <;> by_cases k : x ∈ B <;> simp [flag,h,k] at hx ⊢
  filter_upwards [ae_all_iff.mpr h] with x hx
  obtain ⟨n,hn⟩ := W.exists_mem x
  exact hx n hn

end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
