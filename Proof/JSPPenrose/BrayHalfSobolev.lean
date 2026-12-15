import JSPPenrose.BrayHalfTerminal
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-! Euclidean estimate controlling the square of the missing transition function
by its total variation. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000

namespace Diffuse

theorem euclidean_defect_bound (K : ℝ) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ u : SpatialPoint → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      (∀ z, u z ∈ Icc (0:ℝ) 1) →
      (∫⁻ z, ‖fderiv ℝ u z‖ₑ) ≤ ENNReal.ofReal K →
      (∫⁻ z, ENNReal.ofReal (u z ^ 2)) ≤ B := by
  let p := (3/2:ℝ)
  let μ := (volume : Measure SpatialPoint)
  have hp : Real.HolderConjugate (Module.finrank ℝ SpatialPoint) p := by
    simp only [SpatialPoint,finrank_euclideanSpace,SpatialIndex,Fintype.card_fin]
    constructor <;> norm_num [p]
  refine ⟨lintegralPowLePowLIntegralFDerivConst μ p * (ENNReal.ofReal K) ^ p,
    ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp.symm.nonneg ENNReal.ofReal_ne_top),?_⟩
  intro u hu hu' hb hK
  refine le_trans ?_ ((lintegral_pow_le_pow_lintegral_fderiv μ hu hu' hp).trans
    (mul_le_mul_right (ENNReal.rpow_le_rpow hK hp.symm.nonneg) _))
  apply lintegral_mono
  intro z
  obtain ⟨h₀,h₁⟩ := hb z
  dsimp only
  rw [Real.eNorm_eq_ofReal h₀,ENNReal.ofReal_pow h₀,← ENNReal.rpow_natCast]
  exact ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.ofReal_le_one.mpr h₁)
    (by norm_num [p])
end Diffuse

end JSPPenrose.BrayHalf

