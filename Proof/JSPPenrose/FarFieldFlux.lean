import JSPPenrose.FarFieldModel

/-! Linearity of the radial flux integral for smooth mixed directions. -/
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

lemma radial_sum {u v : E → ℝ} (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z)
    (a c : ℝ) :
    radialDerivative (fun y => a*u y + c*v y) z =
      a*radialDerivative u z + c*radialDerivative v z := by
  simp only [radialDerivative,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold partialDerivative
  rw [fderiv_fun_add (hu.const_mul a) (hv.const_mul c),fderiv_const_mul hu a,
    fderiv_const_mul hv c]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

lemma radial_int (e : AsymptoticEnd X) (hf : C∞ f) (hr : e.radius < r) :
    Integrable (fun u : SpatialUnitSphere => radialDerivative (f ∘ e.chart.symm) (r • (u : E)))
      unitSphereArea := by
  apply integrable_on_coordinateSphere _ (e.radius_pos.trans hr) hr
  simpa only [e.chart_target,pow_one,Function.comp_def] using
    e.radialDerivative_factor_continuousOn f hf 1

lemma radial_add (hf : C∞ f) (hg : C∞ g) (hr : e.radius < r) (a c : ℝ) :
    coordinateSphereIntegral r (radialDerivative ((fun y => a*f y+c*g y) ∘ χ)) =
      a * coordinateSphereIntegral r (radialDerivative (f ∘ χ)) +
      c * coordinateSphereIntegral r (radialDerivative (g ∘ χ)) := by
  have hp := e.radius_pos.trans hr
  rw [← coordinateSphereIntegral_radial_linearCombination hp.le (fun _ => a) (fun _ => c)
    (radial_int e hf hr) (radial_int e hg hr)]
  unfold coordinateSphereIntegral
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have ht : r • (u : E) ∈ e.chart.target := by
    rw [e.chart_target]
    simp only [mem_ofPred_eq,norm_smul,Real.norm_of_nonneg hp.le]
    simpa using hr
  exact radial_sum ((𝐶.scalar_contDiffAt _ hf ht).differentiableAt (by simp))
    ((𝐶.scalar_contDiffAt _ hg ht).differentiableAt (by simp)) a c

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
