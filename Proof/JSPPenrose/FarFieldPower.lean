import JSPPenrose.FarFieldRates

/-! Equivalence between first derivative decay and two pointwise rates on the end. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Normalization
open SmoothFlow Develop ContinuousLinearMap Twist Mean RestCorrection
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 150000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
local notation "𝓕" => cocompact SpatialPoint
variable {x y z p v : E} {L t r c : ℝ}


namespace FarField
open Asymptotics EndJet
open scoped Matrix.Norms.Elementwise
variable {u w : E} {i j k : SpatialIndex}
local notation "F" => Mean.force 1
local notation "I₃" => SpatialIndex
local notation "ℯ" => spatialDirection

variable {G H : Type*} [NormedAddCommGroup G] [NormedAddCommGroup H]
  {g : E → G} {h : E → H} {a b : E → ℝ} {α : Type*}

namespace Rate
variable [NormedSpace ℝ G] {n : ℕ}

lemma value (hd : DerivativeDecay n r g) : Rate r g := by
  obtain ⟨C,_,S,_,he⟩ := hd
  apply bound (C:=C)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop S] with z hz
  simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero] using he 0 (Nat.zero_le n) z hz

lemma first (hd : DerivativeDecay n r g) (hn : 1 ≤ n) : Rate (r+1) (D g) := by
  obtain ⟨C,_,S,_,he⟩ := hd
  apply bound (C:=C)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop S] with z hz
  simpa only [norm_iteratedFDeriv_one,Nat.cast_one] using he 1 hn z hz

omit [NormedSpace ℝ G] in
lemma norm_bound (hg : Rate r g) :
    ∃ C > 0, ∀ᶠ z in 𝓕, ‖g z‖ ≤ C * ‖z‖ ^ (-r) := by
  obtain ⟨C,hC,h⟩ := IsBigO.exists_pos hg
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with z hz
  simpa only [speed,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)] using hz

lemma one (hg : Rate r g) (hd : Rate (r+1) (D g)) : DerivativeDecay 1 r g := by
  obtain ⟨C,hC,h⟩ := hg.norm_bound
  obtain ⟨B,_,h'⟩ := hd.norm_bound
  obtain ⟨L,hL,hb⟩ := ((eventually_gt_atTop 0).and (far _ (h.and h'))).exists
  refine ⟨max C B,lt_max_of_lt_left hC,L,hL,?_⟩
  intro n hn z hz
  obtain ⟨h₁,h₂⟩ := hb z hz.le
  interval_cases n
  · rw [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero]
    exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [norm_iteratedFDeriv_one,Nat.cast_one]
  exact h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Rate

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
