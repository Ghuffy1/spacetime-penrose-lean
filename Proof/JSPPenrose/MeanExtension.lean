import JSPPenrose.EndAnalyticData

/-! Switch from functions smooth at infinity to global representatives without changing any exterior derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Mean
open Twist SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 105000

local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
local notation "G" => Develop.Form SpatialPoint

variable {x y z v : E} {t r : ℝ}

open RestCorrection

lemma beyond {P : E → Prop} (h : ∀ᶠ y in cocompact E, P y) :
    ∃ R : ℝ, 0 < R ∧ ∀ y, R ≤ ‖y‖ → P y := by
  obtain ⟨K,hK,h'⟩ := mem_cocompact.mp h
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  refine ⟨max 1 (C + 1),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro y hy
  apply h'
  intro hm
  have hh : ‖y‖ ≤ C := hC y hm
  linarith [(le_max_right (1:ℝ) (C+1)).trans hy]

lemma neighborhoods {P : E → Prop} (h : ∀ᶠ y in cocompact E, P y) :
    ∀ᶠ y in cocompact E, ∀ᶠ z in 𝓝 y, P z := by
  obtain ⟨K,hK,h'⟩ := mem_cocompact.mp h
  filter_upwards [hK.compl_mem_cocompact] with y hy
  exact mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hy) h'

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

lemma global_extension {n : ℕ∞} (hf : ∀ᶠ y in cocompact E, ContDiffAt ℝ n f y) :
    ∃ g : E → F, ContDiff ℝ n g ∧ g =ᶠ[cocompact E] f := by
  obtain ⟨R,hR,h⟩ := beyond hf
  let ψ : E → E := fun y => R⁻¹ • y
  have hψ (y : E) : ‖ψ y‖ = R⁻¹ * ‖y‖ := by
    rw [show ψ y = R⁻¹ • y from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hR).le]
  have hs : ContDiff ℝ ∞ (fun y => 1 - RestCorrection.cut (ψ y)) :=
    contDiff_const.sub (RestCorrection.cut.smooth.comp (by unfold ψ; fun_prop))
  refine ⟨fun y => (1 - RestCorrection.cut (ψ y)) • f y,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases hy : R ≤ ‖y‖
    · exact (hs.contDiffAt.of_le (by simp)).smul (h y hy)
    apply (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const (lt_of_not_ge hy)] with z hz
    have hz' : ‖ψ z‖ ≤ 2 := by
      rw [hψ,inv_mul_le_iff₀ hR]
      linarith
    rw [cut_inner hz',sub_self,zero_smul]
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (R*3)] with z hz
  have hz' : 3 ≤ ‖ψ z‖ := by rwa [hψ,le_inv_mul_iff₀ hR]
  rw [cut_outer hz',sub_zero,one_smul]

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
