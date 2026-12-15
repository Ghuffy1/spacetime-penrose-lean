import JSPPenrose.FarFieldBlend

/-! Uniform strictly negative source on the shifted data for every positive potential coefficient. -/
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

variable (A : Potential e d) (hg : Scalar e g coulomb)

include hg h in
lemma source_bound (hd : e.HasRequiredDecay d) (ha : 0 < a) (c : ℝ) :
    ∀ᶠ z in 𝓕, ∀ s, 0 ≤ s → s ≤ 1 →
      (𝑫 s).laplacian (blend A g a c) (χ z) + cost (𝑫 s) (blend A g a c) (χ z) ≤
      -(a/2 * A.forcing (χ z)) := by
  have hr := blend_reg A hg a c
  have hd' := (blend_decay A hg a c).mono_order (first:=1) (by norm_num)
  have hap : 0 < a/6 := by positivity
  have ht := ((Rate.constant c).times (laplace_rate hd) (s:=7/2) (by norm_num)).control A.toWeight hap
  have hd₀ := (gradient_cost_decay hd hr hd').control A.toWeight hap
  have hd₁ := (gradient_cost_decay (decay h hd 1) hr hd').control A.toWeight hap
  filter_upwards [blend_laplace A hg a c,ht,hd₀,hd₁] with z he hz h₀ h₁ s hs hs'
  change d.laplacian _ _ + _ ≤ _
  rw [he]
  simp only [Function.comp_apply] at h₀ h₁
  linarith [cost_le Z d (blend A g a c) (χ z) hs hs',
    (Real.le_norm_self _).trans hz,(Real.le_norm_self _).trans h₀,(Real.le_norm_self _).trans h₁,
    mul_nonneg ha.le (A.cost_nonnegative (χ z))]

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
