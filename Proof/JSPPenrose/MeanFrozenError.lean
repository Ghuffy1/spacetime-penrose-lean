import JSPPenrose.MeanVariableError
import JSPPenrose.MeanMonopoleSlope

/-! Freeze the exterior coefficient at the center and remove a constant covector. The error is small on the full half-radius ball. -/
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
  (S : ScalarEnd w V B m)

variable (P : Residual f U) (hw : f =ᶠ[cocompact E] w - model m)
  (hU : U =ᶠ[cocompact E] V - force m)

def affinePart (B : E → G) (m : ℝ) (x : E) := (B x - euclidean E) (force m x)

def remainder (B : E → G) (m : ℝ) (f : E → ℝ) (U : E → E) (x z : E) : Λ :=
  fderiv ℝ f z - affinePart B m x - B x (U z)

include S hw hU in
lemma remainder_eq :
    ∀ᶠ z in cocompact E, ∀ x,
    remainder B m f U x z = (B z - B x) (V z) + (B x - euclidean E) (force m z - force m x) := by
  filter_upwards [neighborhoods hw,hU,S.limit.regular,S.equation,
    tendsto_norm_cocompact_atTop.eventually_gt_atTop 3] with z he hz hd hc h
  intro x
  have h' : f =ᶠ[𝓝 z] w - model m := he
  rw [remainder,affinePart,h'.fderiv_eq,
    fderiv_sub hd ((model_smooth m).differentiable (by simp) _),model_gradient m h,
    hz,Pi.sub_apply,← hc]
  simp only [map_sub,sub_apply]
  abel

include S hw hU in
lemma freeze {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x in cocompact E, ∀ z ∈ closedBall x (‖x‖/2),
      ‖remainder B m f U x z‖ ≤ δ / ‖x‖^3 * ‖z-x‖ := by
  have hh := tendsto_iff_norm_sub_tendsto_zero.mp S.rates.limit
  have hl := hh.mul_const (4 * ‖m‖)
  rw [zero_mul] at hl
  have hp : 0 < δ/16 := by positivity
  filter_upwards [far_uniform (remainder_eq S hw hU),variable_error S hp,
    hl.eventually_lt_const hp,tendsto_norm_cocompact_atTop.eventually_gt_atTop 6]
    with x he hv hc hx
  intro z hz
  have h₁ : 3 < ‖x‖/2 := by linarith
  have h₂ : ‖x‖/2 ≤ ‖x‖ := by linarith
  have h₀ : 0 < ‖x‖ := by linarith
  have h₃ := force_lipschitz m h₁ h₂ (far_ball hz)
  rw [he z hz]
  refine (norm_add_le _ _).trans ((add_le_add (hv z hz)
    ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _)))).trans ?_)
  have hs := mul_le_mul_of_nonneg_right (le_of_lt hc) (norm_nonneg (z-x))
  field_simp
  linarith only [hs]

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
