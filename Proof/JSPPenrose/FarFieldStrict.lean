import JSPPenrose.FarFieldSource

/-! A uniform exterior dominant energy inequality after simultaneous momentum and scalar variations. -/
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

lemma recover_strict (hf : C∞ f) {s b : ℝ} (hs : 0 < s)
    (hp : ∀ y, 0 < 1+s*f y) (y : X) (h₂ : 1+s*f y ≤ 2)
    (hb : 0 < b)
    (hm : -(b*s) ≤ μ d y - Real.sqrt (ν d y))
    (hl : d.laplacian f y + cost d f y ≤ -b) :
    StrictAt (d.conformal (fun y => 1+s*f y) (affineConformalFactor_smooth f hf s) hp) y := by
  have hu := d.conformal_energyMargin_lowerBound (fun y => 1+s*f y)
    (affineConformalFactor_smooth f hf s) hp y
  rw [d.conformalPerturbation_source _ hf s hs.le] at hu
  have hy : 0 < (1+s*f y) ^ 5 := pow_pos (hp _) _
  have hh := mul_le_mul_of_nonneg_left hm (hp y).le
  have h₂' := mul_le_mul_of_nonneg_right h₂ (mul_pos hb hs).le
  have h₃ := mul_le_mul_of_nonneg_left hl hs.le
  unfold cost at h₃
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ hy.le
  exact lt_of_lt_of_le (by linarith only [hh,h₂',h₃,mul_pos hb hs]) hu

include h hg in
theorem strict (hd : e.HasRequiredDecay d) (hc : d.SatisfiesDominantEnergyCondition)
    (ha : 0 < a) (c : ℝ) :
    ∀ᶠ z in 𝓕, ∀ s, 0 < s → s ≤ 1 →
      ∀ hp : ∀ y, 0 < 1+s*blend A g a c y,
        StrictAt ((𝑫 s).conformal (fun y => 1+s*blend A g a c y)
          (affineConformalFactor_smooth _ (blend_reg A hg a c) s) hp) (χ z) := by
  have hap : 0 < a/2 := by positivity
  have ht := (blend_decay A hg a c).tendsto_zero one_pos
  filter_upwards [margin_bound h hd hc A.toWeight hap,source_bound h A hg hd ha c,
    ht.eventually_lt_const one_pos] with z hm hl hz s hs hs' hp
  refine recover_strict (blend_reg A hg a c) hs hp _ ?_ (mul_pos hap (A.forcing_pos _)) (hm s hs.le hs') (hl s hs.le hs')
  simp only [Function.comp_apply] at hz
  linarith [mul_le_mul_of_nonneg_left hz.le hs.le]

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
