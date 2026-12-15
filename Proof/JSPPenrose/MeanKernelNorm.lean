import JSPPenrose.MeanPointValue

/-! An integrable uniform envelope for directional kernel tests in bounded directions. -/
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

def envelope (y : E) := 2 * (‖fderiv ℝ kernel y‖ + kernel y)
def size := ∫ y, envelope y

lemma envelope_integrable : Integrable envelope :=
  ((((kernel_smooth.continuous_fderiv (by simp)).integrable_of_hasCompactSupport
    (kernel_compact.fderiv ℝ)).norm).add kernel_integrable).const_mul 2

lemma envelope_nonneg (y : E) : 0 ≤ envelope y :=
  mul_nonneg (by norm_num) (add_nonneg (norm_nonneg _) (kernel_nn _))

lemma size_nonneg : 0 ≤ size := integral_nonneg envelope_nonneg

lemma partial_le (hv : ‖v‖ ≤ 2) (y : E) :
    ‖partialK v y‖ ≤ envelope y := by
  have he := (fderiv ℝ kernel y).le_opNorm v
  unfold partialK envelope
  linarith [kernel_nn y,mul_le_mul_of_nonneg_left hv (norm_nonneg (fderiv ℝ kernel y))]

lemma weight_le (hv : ‖v‖ ≤ 2) (y : E) : ‖weight v y‖ ≤ envelope y := by
  by_cases hy : ‖y‖ ≤ 1
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (kernel_nn y)]
    have hh := (le_opNorm (fderiv ℝ kernel y) v).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    change ‖partialK v y‖ ≤ _ at hh
    unfold envelope
    linarith [mul_le_of_le_one_right (norm_nonneg (partialK v y)) hy,
      mul_le_mul_of_nonneg_left hv (kernel_nn y)]
  have hz := lt_of_not_ge hy
  rw [weight,partialK_out v hz,kernel_zero hz.le,zero_smul,zero_smul,add_zero,norm_zero]
  exact envelope_nonneg y

lemma enveloped {F : E → ℝ} {D : ℝ} (hd : 0 ≤ D) (h : ∀ y, ‖y‖ ≤ 1 → ‖F y‖ ≤ envelope y * D)
    (hz : ∀ y, 1 < ‖y‖ → F y = 0) : ‖∫ y, F y‖ ≤ size * D := by
  rw [size,← integral_mul_const]
  apply norm_integral_le_of_norm_le (envelope_integrable.mul_const D)
  filter_upwards with y
  by_cases hy : ‖y‖ ≤ 1
  · exact h y hy
  rw [hz y (lt_of_not_ge hy),norm_zero]
  exact mul_nonneg (envelope_nonneg _) hd

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
