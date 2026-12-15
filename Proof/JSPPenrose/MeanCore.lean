import JSPPenrose.MeanTestEstimate
import JSPPenrose.MeanLinearGrowth

/-! A bounded compact-core contribution for arbitrary smooth test functions. -/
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

variable {m : ℝ} {w f : E → ℝ} {V U : E → E} {B : E → G}

variable {g χ : E → ℝ} {D : ℝ}

lemma flux_bound (hu : Continuous U) (hz : NormalFlux U 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : E → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ D, (∀ y, ‖fderiv ℝ g y‖ ≤ D) →
        ‖∫ y, fderiv ℝ g y (U y)‖ ≤ D * C := by
  obtain ⟨R,hR,ht⟩ := hz
  let χ : ContDiffBump (0:E) := ⟨R,R+1,hR,by linarith⟩
  have hh : ContDiff ℝ ∞ χ := χ.contDiff
  have hc : HasCompactSupport χ := χ.hasCompactSupport
  have hi := charge_integral hu hh hc
  refine ⟨∫ y, charge U χ y,integral_nonneg (charge_nonnegative _ _),?_⟩
  intro g hg hk D hD
  have hf : ContDiff ℝ ∞ (trim g χ) := hh.mul (hg.sub contDiff_const)
  have hfk : HasCompactSupport (trim g χ) := hc.mul_right (f' := fun y => g y - g 0)
  have hg' : FlatTest (g - trim g χ) R (g 0) := by
    refine ⟨hg.sub hf,hk.sub hfk,?_⟩
    intro y hy
    have hχ := χ.one_of_mem_closedBall
      (show y ∈ closedBall 0 χ.rIn from mem_closedBall.mpr (by rw [dist_zero_right]; exact hy.le))
    rw [Pi.sub_apply,trim,hχ,one_mul,sub_sub_cancel]
  have he := ht _ _ hg'
  have h₁ (y : E) : fderiv ℝ (g - trim g χ) y (U y) =
      fderiv ℝ g y (U y) - fderiv ℝ (trim g χ) y (U y) := by
    rw [fderiv_sub (hg.differentiable (by simp) y) (hf.differentiable (by simp) y),sub_apply]
  simp_rw [h₁] at he
  rw [integral_sub (integrable_test hg hk hu) (integrable_test hf hfk hu),
    mul_zero,neg_zero,zero_mul,sub_eq_zero] at he
  rw [he,← integral_const_mul]
  exact norm_integral_le_of_norm_le (hi.const_mul D) (Eventually.of_forall (trim_bound hg hh hD U))

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
