import JSPPenrose.MeanLargeScale
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! The inverse squared radius is locally integrable in dimension three with linear growth of its integral. -/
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

def majorant (x : E) := (‖x‖^2)⁻¹

lemma majorant_nonnegative (x : E) : 0 ≤ majorant x := inv_nonneg.mpr (sq_nonneg _)

lemma majorant_integrable (R : ℝ) : IntegrableOn majorant (ball 0 R) := by
  have hd : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by rw [hd]; decide)
    (by rw [hd]; norm_num)
  · filter_upwards with y
    rw [Real.norm_of_nonneg (majorant_nonnegative _),one_mul,Real.rpow_neg (norm_nonneg _),
      Real.rpow_two,majorant]
  exact (by unfold majorant; fun_prop : Measurable majorant).aestronglyMeasurable

lemma dilation_integral (f : E → ℝ) (ht : 0 < t) :
    (∫ y : E, f (t • y)) = (t ^ 3)⁻¹ * ∫ y, f y := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure E) f t (hR := ht.le)
  rw [show Module.finrank ℝ E = 3 from finrank_euclideanSpace_fin,smul_eq_mul] at h
  exact h

lemma majorant_scale (R : ℝ) (ht : 0 < t) :
    (∫ z in ball (0:E) (R*t), majorant z) = t * ∫ z in ball (0:E) R, majorant z := by
  have hh (y : E) : (ball (0:E) (R*t)).indicator majorant (t • y) =
      (t^2)⁻¹ * (ball (0:E) R).indicator majorant y := by
    have he : t • y ∈ ball (0:E) (R*t) ↔ y ∈ ball (0:E) R := by
      rw [mem_ball,mem_ball,dist_zero_right,dist_zero_right,norm_smul,Real.norm_of_nonneg ht.le,
        mul_comm R,mul_lt_mul_iff_right₀ ht]
    by_cases hy : y ∈ ball (0:E) R
    · rw [indicator_of_mem (he.mpr hy),indicator_of_mem hy,majorant,majorant,norm_smul,
        Real.norm_of_nonneg ht.le,mul_pow,mul_inv]
    rw [indicator_of_notMem (mt he.mp hy),indicator_of_notMem hy,mul_zero]
  have h := dilation_integral ((ball (0:E) (R*t)).indicator majorant) ht
  simp_rw [hh] at h
  rw [integral_const_mul,integral_indicator measurableSet_ball,integral_indicator measurableSet_ball] at h
  field_simp at h
  rw [mul_comm R]
  exact h.symm

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
