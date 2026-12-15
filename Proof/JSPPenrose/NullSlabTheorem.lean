import JSPPenrose.NullSlabZero
import JSPPenrose.NullSlabTrace
import JSPPenrose.NullSlabRates

/-! The integrated linear momentum density vanishes in the distinguished direction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace NullEnd.Slab
open Asymptotics Module Bornology RestCorrection
open scoped RealInnerProductSpace
local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "𝓕" => cocompact SpatialPoint
local notation "D" => fderiv ℝ
variable {a b c w x y : E} {f g h : E → ℝ} {s t C : ℝ}
    {B : OrthonormalBasis I ℝ E}

variable {ρ σ : ℝ} {j : E → ℝ}

open Robinson Robinson.EndJet ContinuousLinearMap
open scoped Matrix.Norms.Elementwise
local notation "𝕂" => E → (E →L[ℝ] E →L[ℝ] ℝ)
variable {K : 𝕂} {H : Field}

open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2300000

open Twist.Transverse

theorem vanishing (hk : ContDiff ℝ ∞ K) (hr : 1/2 < ρ)
    (h₁ : K =O[𝓕] powerOf (ρ+1)) (h₂ : D K =O[𝓕] powerOf (ρ+2))
    (B : OrthonormalBasis I ℝ E) (hc : CurlBound K ρ (B 0))
    (hi : Integrable (sumDiag K (B 0))) :
    (∫ x, sumDiag K (B 0) x) = 0 := by
  have ho (i j : I) (hij : i ≠ j) : ⟪B i,B j⟫ = 0 := B.orthonormal.inner_eq_zero hij
  refine integral_zero B (long_reg hk (B 1) (B 2)) (trans_reg hk (B 0) (B 1) (B 2))
    (trans_reg hk (B 0) (B 2) (B 1)) hr hr
    (long_drops hk hc (B.norm_eq_one _) (B.norm_eq_one _) (ho _ _ (by decide))
      (ho _ _ (by decide)) (ho _ _ (by decide)))
    (trans_drops hk h₁ h₂ (ho _ _ (by decide)) (ho _ _ (by decide)))
    (trans_drops hk h₁ h₂ (ho _ _ (by decide)) (ho _ _ (by decide))) hi ?_
  intro x
  rw [trace_basis hk _ _ B,Fin.sum_univ_three]
  have hz : diagonal K (B 0) (B 0) x = 0 := sub_self _
  rw [hz,zero_add,corrected hk]

end NullEnd.Slab

end JSPPenrose.FixedProfileJet.ExhaustionData
