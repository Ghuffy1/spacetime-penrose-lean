import JSPPenrose.MeanResidual

/-! Replacing a test by its central value on a fixed compact core costs at most a constant times its derivative bound. -/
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

def charge (U : E → E) (χ : E → ℝ) (y : E) :=
  (‖χ y‖ + ‖y‖ * ‖fderiv ℝ χ y‖) * ‖U y‖

def trim (g χ : E → ℝ) (y : E) := χ y * (g y - g 0)

lemma charge_nonnegative (U : E → E) (χ : E → ℝ) (y : E) : 0 ≤ charge U χ y := by
  unfold charge
  positivity

lemma charge_integral (hu : Continuous U) (hh : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) : Integrable (charge U χ) := by
  have hd := hh.continuous_fderiv (by simp)
  have he : Continuous (charge U χ) :=
    (hh.continuous.norm.add (continuous_norm.mul hd.norm)).mul hu.norm
  apply he.integrable_of_hasCompactSupport
  have h₁ := hc.norm
  have h₂ := (hc.fderiv ℝ).norm.mul_left (f := fun y => ‖y‖)
  exact (h₁.add h₂).mul_right (f' := fun y => ‖U y‖)

lemma oscillation (hg : ContDiff ℝ ∞ g) (hD : ∀ y, ‖fderiv ℝ g y‖ ≤ D) (y : E) :
    ‖g y - g 0‖ ≤ D * ‖y‖ := by
  simpa only [sub_zero] using
    (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hg.differentiable (by simp) z) (fun z _ => hD z) (mem_univ 0) (mem_univ y)

lemma trim_bound (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ χ)
    (hD : ∀ y, ‖fderiv ℝ g y‖ ≤ D) (U : E → E) (y : E) :
    ‖fderiv ℝ (trim g χ) y (U y)‖ ≤ D * charge U χ y := by
  have h := hg.differentiable (by simp) y
  unfold trim
  rw [fderiv_fun_mul (hh.differentiable (by simp) _) (h.sub_const _),
    fderiv_sub_const,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have h₁ := (fderiv ℝ g y).le_opNorm (U y)
  have h₂ := (fderiv ℝ χ y).le_opNorm (U y)
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right (hD y) (norm_nonneg _))
  refine (add_le_add (mul_le_mul_of_nonneg_left h₃ (norm_nonneg (χ y)))
    (mul_le_mul (oscillation hg hD y) h₂ (norm_nonneg _)
      ((norm_nonneg _).trans (oscillation hg hD y)))).trans_eq ?_
  unfold charge
  ring

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
