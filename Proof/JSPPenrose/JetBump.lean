import JSPPenrose.JetInvariance

/-! Normalized smooth compact averages in an arbitrary open set of admissible translations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.JetRegularity
open ContinuousLinearMap
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 256

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
local notation "D" => fderiv ℝ


variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {u : E × E → F} {M : Set E}

theorem bump_in {U : Set E} {x : E} (h : U ∈ 𝓝 x) :
    ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ U ∧ (∫ y, b y) = 1 := by
  obtain ⟨f,hf,hc,hs,hn,hx⟩ := exists_contDiff_tsupport_subset (n := ⊤) h
  have hpos := hs.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ := volume) hc (fun y => (hn (mem_range_self y)).1) (x := x) (by rw [hx];norm_num)
  let c := (∫ y, f y)⁻¹
  refine ⟨fun y => c * f y,contDiff_const.mul hs,?_,?_,?_⟩
  · apply HasCompactSupport.intro (K := tsupport f) hc
    exact fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  · apply Subset.trans _ hf
    apply closure_minimal _ (isClosed_tsupport f)
    intro y hy
    by_contra hn'
    exact hy (by simp [image_eq_zero_of_notMem_tsupport hn'])
  · rw [integral_const_mul,inv_mul_cancel₀ hpos.ne']

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
