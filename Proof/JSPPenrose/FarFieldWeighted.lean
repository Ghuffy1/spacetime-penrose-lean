import JSPPenrose.FarFieldTotal

/-! A joint bound for the absolute energy and momentum norm under conformal change. -/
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

lemma total_weighted (d : SmoothInitialData X) (hf : C∞ f)
    (hp : ∀ y, 0 < f y) (y : X) :
    f y ^ 5 * total (d.conformal f hf hp) y ≤
      f y * total d y + 4 * (‖d.laplacian f y‖ + cost d f y) := by
  have hj := d.covectorNorm_add_le y (f y • d.momentumCovector y)
    ((4:ℝ) • d.secondFundamentalForm y (d.gradient f y))
  rw [d.covectorNorm_smul,d.covectorNorm_smul,abs_of_pos (hp y),abs_of_pos (by norm_num : (0:ℝ)<4),
    ← d.sqrt_intrinsicMomentumNormSq] at hj
  have hu := norm_sub_le (f y * μ d y) (4 * d.laplacian f y)
  rw [← d.conformal_intrinsicEnergyDensity_weighted _ hf hp y,norm_mul,norm_mul,norm_mul,
    Real.norm_of_nonneg (pow_pos (hp _) 5).le,Real.norm_of_nonneg (hp _).le,
    Real.norm_of_nonneg (by norm_num : (0:ℝ)≤4)] at hu
  unfold total intrinsicMomentumNorm cost
  rw [mul_add,d.conformal_momentumNorm_weighted]
  linarith

lemma total_affine (d : SmoothInitialData X) (hf : C∞ f)
    {s : ℝ} (hs : 0 ≤ s) (hp : ∀ y, 0 < 1+s*f y) (y : X) :
    (1+s*f y)^5 * total (d.conformal (fun y => 1+s*f y)
      (affineConformalFactor_smooth f hf s) hp) y ≤ (1+s*f y)*total d y +
      4*s*(‖d.laplacian f y‖ + cost d f y) := by
  have hu := total_weighted d (affineConformalFactor_smooth f hf s) hp y
  have hh := d.conformalPerturbation_source f hf s hs y
  rw [d.laplacian_affine f hf 1 s] at hu hh
  rw [norm_mul,Real.norm_of_nonneg hs] at hu
  unfold cost at *
  linarith only [hu,hh]

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
