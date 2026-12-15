import JSPPenrose.AMOuterTransverseProjection
import JSPPenrose.AMOuterTransverseRates

/-! Decay of transverse components of the metric covector dual to the shift. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 105000



local notation "ι₃" => (𝓡∂ 3)
local notation "ι₁" => 𝓘(ℝ,ℝ)
local notation "∂₃" => mvfderiv (I:=𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
variable {e : AsymptoticEnd X} {L : ℝ} {y : E} {p : X}
    {ℓ : Λ} {u : ℝ} {v : E}

namespace Transverse

open scoped Develop.Instances RealInnerProductSpace Matrix.Norms.Elementwise
open Develop Asymptotics
local notation "𝓕" => cocompact SpatialPoint
local notation "B" => Develop.Form SpatialPoint
local notation "D" => fderiv ℝ
local notation "C" => e.toSmoothCoordinateChart
variable {ρ : ℝ} {w a b t : E}

open EndJet
variable (hd : e.HasRequiredDecay d) (hy : Falloff (e.toSmoothCoordinateChart.vectorInCoordinates R.Y) w)
include hd hy

lemma pair_falloff (a : E) : Falloff (pair C R a) ⟪w,a⟫ := by
  let P := fun z : B × E => z.1 z.2 a
  have hp : ContDiff ℝ 1 P := (contDiff_fst.clm_apply contDiff_snd).clm_apply contDiff_const
  exact ((form_rates hd).prod hy).comp hp.contDiffAt

lemma pair_large (hw : ‖w‖ = 1) : ∀ᶠ y in 𝓕, 1/2 < pair C R w y := by
  have hh := (pair_falloff hd hy w).limit
  rw [real_inner_self_eq_norm_sq,hw,one_pow] at hh
  exact hh.eventually_const_lt (by norm_num)

lemma pair_rate (ha : ⟪w,a⟫ = 0) : pair C R a =O[𝓕] powerOf (1/2) := by
  have hh := (pair_falloff hd hy a).value
  simp only [ha,sub_zero] at hh
  have hp : ∀ᶠ z in 𝓕, 0 < rootRadius z :=
    large.mono (fun _ hz => Real.sqrt_pos.mpr (zero_lt_one.trans_le hz))
  apply (little_weight hp hh).isBigO.congr' EventuallyEq.rfl
  filter_upwards with z
  rw [powerOf,Real.rpow_neg (norm_nonneg _),rootRadius,Real.sqrt_eq_rpow]

end Transverse

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
