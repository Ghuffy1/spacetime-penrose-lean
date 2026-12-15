import JSPPenrose.FarFieldAbsolute

/-! An integrable exterior majorant independent of the path parameter. -/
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

local notation "J" => SmoothInitialData.intrinsicMomentumNorm

lemma compare_total {S T U C B f s b ℓ : ℝ}
    (hs' : s ≤ 1) (h₀ : 1/2 ≤ f) (h₁ : f ≤ 2)
    (hS : 0 ≤ S) (hT : 0 ≤ T)
    (ht : T ≤ U + 3*b) (hc : C ≤ 2*b) (hl : ℓ ≤ (2*B + 1)*b)
    (hp : 0 ≤ ℓ + C)
    (hm : f^5*S ≤ f*T + 4*s*(ℓ+C)) :
    S ≤ 64 * U + (576 + 256*B)*b := by
  have hh := pow_le_pow_left₀ (by norm_num) h₀ 5
  have hm' := mul_le_mul_of_nonneg_right (show 4*s ≤ 4 by linarith only [hs']) hp
  linarith only [ht,hc,hl,hm,hm',mul_le_mul_of_nonneg_right hh hS,
    mul_le_mul_of_nonneg_right h₁ hT]

include hg h in
lemma total_bound (hd : e.HasRequiredDecay d) (a c : ℝ) :
    ∀ᶠ z in 𝓕, ∀ s, 0 ≤ s → s ≤ 1 →
      ∀ hp : ∀ y, 0 < 1+s*blend A g a c y,
      total ((𝑫 s).conformal (fun y => 1+s*blend A g a c y)
        (affineConformalFactor_smooth _ (blend_reg A hg a c) s) hp) (χ z) ≤
        64 * total d (χ z) + (576 + 256*‖a‖)*A.forcing (χ z) := by
  have ht := (blend_decay A hg a c).tendsto_zero one_pos
  filter_upwards [total_shift h hd A.toWeight,cost_bound h A hg hd a c,laplace_bound A hg hd a c,
    ht.norm.eventually_lt_const (by norm_num : ‖(0:ℝ)‖ < 1/2)] with z hu hv hw hz s hs hs' hp
  have hm := total_affine (𝑫 s) (blend_reg A hg a c) hs hp (χ z)
  have hx : |s*blend A g a c (χ z)| < 1/2 := by
    rw [abs_mul,abs_of_nonneg hs]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hs') hz
  rw [abs_lt] at hx
  exact compare_total hs' (by linarith only [hx]) (by linarith only [hx])
    (total_nonneg _ _) (total_nonneg _ _) (hu s hs hs') (hv s hs hs') hw
    (add_nonneg (norm_nonneg _) ((𝑫 s).covectorNorm_nonneg _ _)) hm

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
