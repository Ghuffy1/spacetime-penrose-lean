import JSPPenrose.FarFieldCoefficient

/-! Recovery of the normalized stress sample from the intrinsic joint variation. -/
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

lemma dyad_first (Z : Dyads X) (d : SmoothInitialData X) (w : X → ℝ) :
    ∃ (u : X → ℝ) (L : ∀ x, SpatialTangent x →L[ℝ] ℝ), Moments.Feasible.First d (Z.family d) 0 u L ∧
      ∀ ξ : Ray d, dyadSample d w Z (some ξ) = (u ξ.base + L ξ.base ξ.v) / w ξ.base := by
  obtain ⟨k,r⟩ := EndStress.response Z d w
  have j := Polynomial.tensor_jet k.toFields
  rw [family_data k.toFields] at j
  obtain ⟨L,hL,ht⟩ := j.first k.divergence k.regular
  refine ⟨_,_,hL,?_⟩
  intro ξ
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  obtain ⟨B,H,_⟩ := Parallel.frame d ξ.base (stdOrthonormalBasis ℝ (SpatialTangent ξ.base))
  obtain ⟨V,hv,he⟩ := Parallel.extend d ξ.v
  have hv' := r ξ _ B H V hv he
  rw [← ht H V hv,he,Feasible.read] at hv'
  simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply,zero_apply,map_zero,sub_zero,
    mul_div_assoc] at hv'
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hv'

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
