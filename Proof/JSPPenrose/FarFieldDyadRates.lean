import JSPPenrose.FarFieldDyadFirst

/-! Identify the two first coefficients in the physical chart and bound both. -/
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

open Moments Moments.Parallel Moments.Velocity Moments.Velocity.Directions
variable [T2Space X]
local notation "𝑳" => EndStress.deformation Z d
variable {w : X → ℝ}

variable {u₀ : X → ℝ} {L₀ : ∀ y : X, SpatialTangent y →L[ℝ] ℝ}

include h in
lemma dyad_rates (hd : e.HasRequiredDecay d) (k : Moments.Feasible.First d 𝑫 0 u₀ L₀) :
    Rate (7/2) (u₀ ∘ χ) ∧
    Rate (7/2) (fun z => d.covectorNorm (χ z) (L₀ (χ z))) := by
  constructor
  · apply (velocity_rate hd p).congr
    filter_upwards [energy_uniform h] with z hz
    exact (coefficient (k.energy (χ z)) hz).symm
  apply (increment_rate h hd).congr
  filter_upwards [increments h] with z hz
  have he : L₀ (χ z) = increment Z d (χ z) := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨V,hv,hV⟩ := Parallel.extend d v
    rw [← hV]
    refine coefficient (k.momentum (χ z) V hv.reg) (u:=d.momentumCovector (χ z) (V (χ z)))
      (k:=0) ?_
    intro s
    rw [hz s]
    simp only [add_apply,smul_apply,smul_eq_mul,mul_zero,add_zero]
  rw [he]

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
