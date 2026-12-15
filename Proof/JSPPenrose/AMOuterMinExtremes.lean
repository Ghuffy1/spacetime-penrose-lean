import JSPPenrose.AMOuterMinPhase

/-! Positive phase density detects both height tails of a good approximation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

def tolerance : ℝ := min (Real.smoothTransition (1/4)) (1 - Real.smoothTransition (3/4))

theorem tolerance_pos : 0 < tolerance :=
  lt_min (Real.smoothTransition.pos_of_pos (by norm_num))
    (sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one (by norm_num)))

theorem high_tail {t h : ℝ} (ha : 0 < α) (ha' : α ≤ 1/12)
    (hh : |α*h| ≤ 1/12) (he : |ramp α t - 1| < tolerance) : h + 2 < t := by
  by_contra! hn
  have hr : ramp α t ≤ Real.smoothTransition (3/4) := by
    apply Real.smoothTransition.monotone
    linarith only [(abs_le.mp hh).2,mul_le_mul_of_nonneg_left hn ha.le,ha']
  have ht := he.trans_le (min_le_right _ _)
  linarith only [hr,(abs_lt.mp ht).1]

theorem low_tail {t h : ℝ} (ha : 0 < α) (ha' : α ≤ 1/12)
    (hh : |α*h| ≤ 1/12) (he : |ramp α t - 0| < tolerance) : t < h - 2 := by
  by_contra! hn
  have hr : Real.smoothTransition (1/4) ≤ ramp α t := by
    apply Real.smoothTransition.monotone
    linarith only [(abs_le.mp hh).1,mul_le_mul_of_nonneg_left hn ha.le,ha']
  have ht := he.trans_le (min_le_left _ _)
  linarith only [hr,(abs_lt.mp ht).2]

theorem errorL1_detect (hE : MeasurableSet E) (hK : IsCompact K)
    (hS : MeasurableSet S) (hsk : S ⊆ K) (hv : 0 < D.volume S) :
    ∃ e > (0:ℝ), ∀ f : M → ℝ, SmoothUnit f → errorL1 D E K f ≤ e →
      ∃ x ∈ S, miss E f x < tolerance := by
  have ht : D.volume S < ⊤ := (measure_mono hsk).trans_lt (D.volume_compact_lt_top hK)
  have hp : 0 < D.volume.real S := ENNReal.toReal_pos hv.ne' ht.ne
  have hb := mul_pos hp tolerance_pos
  refine ⟨_,half_pos hb,?_⟩
  intro f hf he
  by_contra! hh
  have hi := integrable_miss D hK hE hf
  have h₁ := setIntegral_mono_on (integrableOn_const (C:=tolerance) ht.ne)
    (hi.mono_set hsk) hS hh
  have h₂ := setIntegral_mono_set hi (Eventually.of_forall (fun _ => abs_nonneg _))
    (show S ≤ᵐ[D.volume] K from Eventually.of_forall fun _ h => hsk h)
  rw [setIntegral_const,smul_eq_mul] at h₁
  exact (not_le_of_gt (half_lt_self hb)) (h₁.trans (h₂.trans he))

theorem phase_detect (hE : MeasurableSet E) (hK : IsCompact K)
    (hS : MeasurableSet S) (hp : p ∈ phase D S) (hpk : p ∈ interior K) (hT : T ∈ 𝓝 p) :
    ∃ e > (0:ℝ), ∀ f : M → ℝ, SmoothUnit f → errorL1 D E K f ≤ e →
      ∃ x ∈ T, x ∈ S ∧ miss E f x < tolerance := by
  obtain ⟨U,ht,ho,hpU⟩ := mem_nhds_iff.mp (inter_mem hT (isOpen_interior.mem_nhds hpk))
  obtain ⟨e,he,H⟩ := errorL1_detect hE hK (ho.measurableSet.inter hS)
    (fun _ hx => interior_subset (ht hx.1).2) (hp U (ho.mem_nhds hpU))
  refine ⟨e,he,?_⟩
  intro f hf h
  obtain ⟨x,hx,hh⟩ := H f hf h
  exact ⟨x,(ht hx.1).1,hx.2,hh⟩

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
