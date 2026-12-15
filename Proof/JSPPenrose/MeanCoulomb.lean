import JSPPenrose.EndAnalyticData
import JSPPenrose.CoulombFlux

/-! A smooth monopole model with the same exterior flux and a compactly supported divergence. -/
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
variable {m c R : ℝ} {g : E → ℝ}

def model (m : ℝ) (z : E) := 1 - m * coulomb z
def force (m : ℝ) (z : E) := m • (RestCorrection.weight z • z)

lemma model_smooth (m : ℝ) : ContDiff ℝ ∞ (model m) :=
  contDiff_const.sub (contDiff_const.mul coulomb_smooth)

lemma force_smooth (m : ℝ) : ContDiff ℝ ∞ (force m) :=
  (contDiff_const (c := m)).smul (RestCorrection.weight_smooth.smul contDiff_id)

lemma model_gradient (m : ℝ) (hy : 3 < ‖y‖) :
    fderiv ℝ (model m) y = euclidean E (force m y) := by
  rw [show model m = fun z => 1 - m * coulomb z from rfl,
    (((coulomb_diff hy).const_mul m).const_sub 1).fderiv]
  apply ContinuousLinearMap.ext
  intro v
  rw [force,map_smul,map_smul,smul_apply,smul_apply,neg_apply,smul_apply,smul_apply,
    RestCorrection.weight,coulomb_value hy.le]
  change - (m * (- (‖y‖⁻¹ ^ 3) * ⟪y,v⟫)) = m * (‖y‖⁻¹ ^ 3 * ⟪y,v⟫)
  ring

lemma power_divergence (hg : FlatTest g 4 c) (y : E) :
    spatialDivergence (radialVector (g * RestCorrection.weight)) y =
    fderiv ℝ g y (force 1 y) + c * spatialDivergence (radialVector RestCorrection.weight) y := by
  have he : g y * spatialDivergence (radialVector RestCorrection.weight) y =
      c * spatialDivergence (radialVector RestCorrection.weight) y := by
    by_cases h : ‖y‖ < 4
    · rw [hg.flat y h]
    rw [radial_weight_exterior (by linarith : 3 < ‖y‖),mul_zero,mul_zero]
  rw [← he,radial_divergence (f := g * RestCorrection.weight) (hg.smooth.mul RestCorrection.weight_smooth),radial_divergence RestCorrection.weight_smooth,
    fderiv_mul (hg.smooth.differentiable (by simp) _)
      (RestCorrection.weight_smooth.differentiable (by simp) _),force,one_smul,map_smul]
  simp only [Pi.mul_apply,add_apply,smul_apply,smul_eq_mul]
  ring

lemma force_flux (m : ℝ) : NormalFlux (force m) m := by
  refine ⟨4,by norm_num,?_⟩
  intro g c hg
  have hc : HasCompactSupport (radialVector (g * RestCorrection.weight)) := by
    apply hg.compact.mono'
    intro z hz
    by_contra h
    apply hz
    funext i
    simp [radialVector,show g z = 0 from image_eq_zero_of_notMem_tsupport h]
  have ht := integral_spatialDivergence_eq_zero
    ((radial_smooth (f := g * RestCorrection.weight) (hg.smooth.mul RestCorrection.weight_smooth)).of_le (by simp)) hc
  have hi : Integrable (fun z => fderiv ℝ g z (force 1 z)) := by
    apply ((hg.smooth.continuous_fderiv (by simp)).clm_apply
      (force_smooth 1).continuous).integrable_of_hasCompactSupport
    apply (hg.compact.fderiv ℝ).mono'
    intro z hz
    by_contra h
    exact hz (by dsimp only; rw [image_eq_zero_of_notMem_tsupport h,zero_apply])
  simp_rw [power_divergence hg] at ht
  rw [integral_add hi (RestCorrection.weight_integrable.const_mul c),integral_const_mul,RestCorrection.weight_total] at ht
  have h (z : E) : fderiv ℝ g z (force m z) = m * fderiv ℝ g z (force 1 z) := by
    rw [force,force,one_smul,map_smul,smul_eq_mul]
  simp_rw [h]
  rw [integral_const_mul]
  linear_combination m * ht

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
