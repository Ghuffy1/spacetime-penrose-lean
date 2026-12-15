import JSPPenrose.NullSlabDifferentials

/-! Adding the divergence of an antisymmetric tensor replaces the longitudinal traction by a transverse Codazzi error. -/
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

def moment (K : 𝕂) (a b x : E) :=
  linear a x * entry K b b x - linear b x * entry K b a x

def long (K : 𝕂) (a b x : E) :=
  along a (moment K a b) x + along b (moment K b a) x -
    (entry K a a x + entry K b b x)

def trans (K : 𝕂) (w a b x : E) :=
  entry K a w x - along w (moment K a b) x

def diagonal (K : 𝕂) (w a x : E) :=
  along a (entry K a w) x - along w (entry K a a) x

lemma moment_reg (hk : ContDiff ℝ ∞ K) (a b : E) : ContDiff ℝ ∞ (moment K a b) :=
  ((linear_reg a).mul (entry_reg hk b b)).sub ((linear_reg b).mul (entry_reg hk b a))

lemma long_reg (hk : ContDiff ℝ ∞ K) (a b : E) : ContDiff ℝ ∞ (long K a b) :=
  ((along_reg (moment_reg hk a b) a).add (along_reg (moment_reg hk b a) b)).sub
    ((entry_reg hk a a).add (entry_reg hk b b))

lemma trans_reg (hk : ContDiff ℝ ∞ K) (w a b : E) : ContDiff ℝ ∞ (trans K w a b) :=
  (entry_reg hk a w).sub (along_reg (moment_reg hk a b) w)

lemma moment_deriv (hk : ContDiff ℝ ∞ K) (w a b x : E) :
    along w (moment K a b) x =
      (⟪a,w⟫ * entry K b b x + linear a x * D K x w b b) -
      (⟪b,w⟫ * entry K b a x + linear b x * D K x w b a) := by
  unfold moment
  rw [along_sub ((linear_reg a).mul (entry_reg hk b b)) ((linear_reg b).mul (entry_reg hk b a))]
  rw [along_mul (linear_reg a) (entry_reg hk b b),along_mul (linear_reg b) (entry_reg hk b a),
    along_entry hk,along_entry hk,along_linear,along_linear]

lemma long_eq (hk : ContDiff ℝ ∞ K) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a,b⟫ = 0) (x : E) :
    long K a b x = linear a x * (D K x a b b - D K x b a b) +
      linear b x * (D K x b a a - D K x a b a) := by
  rw [long,moment_deriv hk,moment_deriv hk,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,ha,hb,real_inner_comm a b,hab]
  ring

lemma corrected (hk : ContDiff ℝ ∞ K) (w a b x : E) :
    diagonal K w a x + diagonal K w b x =
    along w (long K a b) x + along a (trans K w a b) x + along b (trans K w b a) x := by
  have h₁ := moment_reg hk a b
  have h₂ := moment_reg hk b a
  unfold long trans
  rw [along_sub ((along_reg h₁ a).add (along_reg h₂ b)) ((entry_reg hk a a).add (entry_reg hk b b)),
    along_sub (entry_reg hk a w) (along_reg h₁ w),along_sub (entry_reg hk b w) (along_reg h₂ w),
    along_add (along_reg h₁ a) (along_reg h₂ b),along_add (entry_reg hk a a) (entry_reg hk b b),
    commute h₁ a w,commute h₂ b w]
  unfold diagonal
  ring

end NullEnd.Slab

end JSPPenrose.FixedProfileJet.ExhaustionData
