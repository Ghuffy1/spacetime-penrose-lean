import JSPPenrose.NullSlabCorrection
import JSPPenrose.AMOuterTransverseRates

/-! Decay of the corrected traction from the transverse Codazzi estimate. -/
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

open Twist.Transverse
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 144000

lemma coord_rate (a : E) : linear a =O[𝓕] powerOf (-1) := by
  apply IsBigO.of_bound ‖a‖
  filter_upwards with y
  rw [powerOf,neg_neg,Real.rpow_one,norm_norm]
  exact norm_inner_le_norm _ _

lemma linear_factor (h : Drops s f) (a : E) (ht : -1+s = t) :
    Drops t (fun y => linear a y * f y) :=
  ((coord_rate a).mul h).congr' EventuallyEq.rfl (product ht)

def CurlBound (K : 𝕂) (ρ : ℝ) (w : E) : Prop :=
  ∀ a b c : E, ⟪w,a⟫ = 0 → ⟪w,b⟫ = 0 →
    Drops (5/2 + ρ) (fun x => D K x a b c - D K x b a c)

lemma long_drops (hk : ContDiff ℝ ∞ K) (hc : CurlBound K ρ w) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a,b⟫ = 0) (hwa : ⟪w,a⟫ = 0) (hwb : ⟪w,b⟫ = 0) :
    Drops (3/2 + ρ) (long K a b) := by
  have he : -1 + (5/2 + ρ) = 3/2 + ρ := by ring
  rw [funext (long_eq hk ha hb hab)]
  exact IsBigO.add (linear_factor (hc a b b hwa hwb) a he)
    (linear_factor (hc b a a hwb hwa) b he)

lemma trans_drops (hk : ContDiff ℝ ∞ K) (h₁ : K =O[𝓕] powerOf (ρ+1))
    (h₂ : D K =O[𝓕] powerOf (ρ+2)) (hwa : ⟪w,a⟫ = 0) (hwb : ⟪w,b⟫ = 0) :
    Drops (1 + ρ) (trans K w a b) := by
  have h (b c : E) : Drops (ρ+2) (fun y => D K y w b c) :=
    fixed_big (fixed_big (fixed_big h₂ w) b) c
  have h₀ : entry K a w =O[𝓕] powerOf (1+ρ) := by
    rw [add_comm]
    exact fixed_big (fixed_big h₁ a) w
  have he : -1 + (ρ+2) = 1 + ρ := by ring
  apply IsBigO.sub h₀
  apply (IsBigO.sub (linear_factor (h b b) a he) (linear_factor (h b a) b he)).congr' _
    EventuallyEq.rfl
  filter_upwards with x
  rw [moment_deriv hk,real_inner_comm w a,hwa,real_inner_comm w b,hwb,zero_mul,zero_mul,
    zero_add,zero_add]

end NullEnd.Slab

end JSPPenrose.FixedProfileJet.ExhaustionData
