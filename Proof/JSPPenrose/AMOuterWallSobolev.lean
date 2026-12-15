import JSPPenrose.AMOuterWallPatch
import JSPPenrose.BrayHalfSobolev
import JSPPenrose.DeGiorgiBallCutoff

/-! Euclidean L¹ Sobolev estimate in polynomial form for smooth unit transitions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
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

namespace Wall
open Robinson.Cuts
local notation "V" => SpatialPoint
local notation "dV" => (volume : Measure SpatialPoint)
variable {z : BoundaryPoint M} {x y : SpatialPoint} {R r t s : ℝ} {U W : Set SpatialPoint}
    {A : ℝ} {χ : SpatialPoint → ℝ} {G : ℕ → M → ℝ} {κ : ℕ → ℝ}

theorem sobolev :
    ∃ C > (0:ℝ), ∀ u : V → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      (∀ x, u x ∈ Icc (0:ℝ) 1) →
      (∫ x, u x ^ 2) ^ 2 ≤ C * (∫ x, ‖fderiv ℝ u x‖) ^ 3 := by
  let p := (3/2:ℝ)
  let μ := (volume : Measure V)
  let K := lintegralPowLePowLIntegralFDerivConst μ p
  have hp : Real.HolderConjugate (Module.finrank ℝ SpatialPoint) p := by
    simp only [SpatialPoint,finrank_euclideanSpace,SpatialIndex,Fintype.card_fin]
    constructor <;> norm_num [p]
  refine ⟨(K:ℝ)^2+1,by positivity,?_⟩
  intro u hu hc hb
  have h : (∫⁻ x, ENNReal.ofReal (u x ^ 2)) ≤ (K:ℝ≥0∞) * (∫⁻ x, ‖fderiv ℝ u x‖ₑ) ^ p := by
    refine le_trans ?_ (lintegral_pow_le_pow_lintegral_fderiv μ hu hc hp)
    apply lintegral_mono
    intro x
    obtain ⟨h₀,h₁⟩ := hb x
    dsimp only
    rw [Real.eNorm_eq_ofReal h₀,ENNReal.ofReal_pow h₀,← ENNReal.rpow_natCast]
    exact ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.ofReal_le_one.mpr h₁)
      (by norm_num [p])
  have hi : Integrable (fun x => u x ^ 2) μ :=
    (show Continuous (fun x => u x ^ 2) from hu.continuous.pow 2).integrable_of_hasCompactSupport
      (hc.comp_left (g:=fun x : ℝ => x ^ 2) (by simp))
  have hj : Integrable (fun x => fderiv ℝ u x) μ :=
    (hu.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hc.fderiv ℝ)
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp.symm.nonneg hj.hasFiniteIntegral.ne)) h
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
    ENNReal.toReal_mul,ENNReal.coe_toReal,← ENNReal.toReal_rpow,
    ← ofReal_integral_norm_eq_lintegral_eNorm hj,ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)] at ht
  have hn : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ := integral_nonneg fun _ => norm_nonneg _
  have hh := pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) ht 2
  rw [mul_pow,← Real.rpow_mul_natCast hn,show p * ((2:ℕ):ℝ) = 3 by norm_num [p],
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
