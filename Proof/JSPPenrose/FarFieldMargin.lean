import JSPPenrose.FarFieldCost
import JSPPenrose.FeasibleTail

/-! The loss of the energy margin is uniformly negligible relative to the forcing. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Normalization
open SmoothFlow Develop ContinuousLinearMap Twist Mean RestCorrection
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 150000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
local notation "𝓕" => cocompact SpatialPoint
variable {x y z p v : E} {L t r c : ℝ}


namespace FarField
open Asymptotics EndJet
open scoped Matrix.Norms.Elementwise
variable {u w : E} {i j k : SpatialIndex}
local notation "F" => Mean.force 1
local notation "I₃" => SpatialIndex
local notation "ℯ" => spatialDirection

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {e : AsymptoticEnd X}
  {f g : X → ℝ}
open AsymptoticEnd SmoothInitialData
local notation "𝒈" => e.metricInCoordinates d
local notation "𝒌" => e.tensorInCoordinates d
local notation "𝐶" => e.toSmoothCoordinateChart

variable {Z : Dyads X} (h : Dyads.Matches e d Z p)
local notation "𝑫" => Z.family d

open Moments.Feasible
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "χ" => e.chart.symm
local notation "μ" => SmoothInitialData.intrinsicEnergyDensity
local notation "ν" => SmoothInitialData.intrinsicMomentumNormSq
variable {a : ℝ}

lemma Rate.small {G : Type*} [NormedAddCommGroup G] {g : E → G} (A : Weight e d)
    (hg : Rate (7/2) g) :
    g =o[𝓕] (A.forcing ∘ χ) := by
  obtain ⟨C,_,hc⟩ := hg.norm_bound
  exact A.small_error (p:=7/2) (K:=C) (by linarith [A.small]) hc

lemma Rate.control {G : Type*} [NormedAddCommGroup G] {g : E → G} (A : Weight e d)
    (hg : Rate (7/2) g) (ha : 0 < a) :
    ∀ᶠ z in 𝓕, ‖g z‖ ≤ a * A.forcing (χ z) := by
  filter_upwards [(hg.small A).bound ha] with z hz
  rwa [Function.comp_apply,Real.norm_of_nonneg (A.forcing_pos _).le] at hz

include h in
lemma momentum_bound : ∀ᶠ z in 𝓕, ∀ s, 0 ≤ s →
    Real.sqrt (ν (𝑫 s) (χ z)) ≤ Real.sqrt (ν d (χ z)) +
      s * d.covectorNorm (χ z) (increment Z d (χ z)) := by
  filter_upwards [increments h] with z hz s hs
  rw [sqrt_intrinsicMomentumNormSq,sqrt_intrinsicMomentumNormSq,hz]
  change d.covectorNorm _ _ ≤ _
  refine (d.covectorNorm_add_le _ _ _).trans ?_
  rw [d.covectorNorm_smul,abs_of_nonneg hs]

lemma lower {b u v s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hu : ‖u‖ ≤ b) (hv : ‖v‖ ≤ b) :
    -(2*b*s) ≤ s*u + s^2*v := by
  have h₁ := (neg_le_abs u).trans hu
  have h₂ := (neg_le_abs v).trans hv
  have hb := (norm_nonneg u).trans hu
  nlinarith [mul_le_mul_of_nonneg_left h₁ hs,mul_le_mul_of_nonneg_left h₂ (sq_nonneg s),
    mul_le_mul_of_nonneg_right (show s^2 ≤ s by nlinarith) hb]

include h in
lemma margin_bound (hd : e.HasRequiredDecay d) (hc : d.SatisfiesDominantEnergyCondition)
    (A : Weight e d) (ha : 0 < a) :
    ∀ᶠ z in 𝓕, ∀ s, 0 ≤ s → s ≤ 1 →
      -(a * A.forcing (χ z) * s) ≤ μ (𝑫 s) (χ z) - Real.sqrt (ν (𝑫 s) (χ z)) := by
  have hap : 0 < a/3 := by positivity
  filter_upwards [energy_uniform h,momentum_bound h,(velocity_rate hd p).control A hap,
    ((quadratic_rate hd p).le (t:=7/2) (by norm_num)).control A hap,
    (increment_rate h hd).control A hap] with z he hm hu hv hj s hs hs'
  rw [he s]
  have h₀ : Real.sqrt (ν d (χ z)) ≤ μ d (χ z) := hc _
  linarith [lower hs hs' hu hv,hm s hs,
    mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans hj) hs]

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
