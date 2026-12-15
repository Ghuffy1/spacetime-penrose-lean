import JSPPenrose.FarFieldFlux

/-! Exact simultaneous change of both ADM charges under the exterior model. -/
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

variable {q : ADMCharges 𝒈 𝒌} {β : Boost} {s : ℝ}
local notation "𝑢" => blend A g
local notation "𝑪" => model Z d

include hg in
lemma flux (a c : ℝ) :
    Tendsto (fun r => coordinateSphereIntegral r (radialDerivative (𝑢 a c ∘ χ)))
      atTop (𝓝 (a*A.flux + c*(4*Real.pi*(-1)))) := by
  apply ((A.radial_flux.const_mul a).add (hg.flux.const_mul c)).congr'
  filter_upwards [eventually_gt_atTop e.radius] with r hr
  exact (radial_add A.reg hg.smooth hr a c).symm

def displacement (A : Potential e d) (a c : ℝ) := a * (-A.flux / (2 * Real.pi)) + c * 2

def price (A : Potential e d) (β : Boost) (a c : ℝ) (p : E) :=
  a * A.price β + c * (β.γ * 2) + ⟪-β.p, (1/2:ℝ) • p⟫

include h in
theorem charges (hd : e.HasRequiredDecay d) (q : ADMCharges 𝒈 𝒌) (a c s : ℝ)
    (hp : ∀ y, 0 < 1+s*𝑢 a c y) :
    ∃ q' : ADMCharges (e.metricInCoordinates (𝑪 (blend_reg A hg a c) s hp))
      (e.tensorInCoordinates (𝑪 (blend_reg A hg a c) s hp)),
      q'.energy = q.energy + s * displacement A a c ∧
      q'.momentum = q.momentum + s • ((1/2:ℝ) • p) := by
  obtain ⟨q₀,hE,hM⟩ := Dyads.charges h q s
  have hf := blend_reg A hg a c
  obtain ⟨q',he,hm⟩ := e.exists_conformal_admCharges_of_first_order_decay (𝑫 s) _
    (affineConformalFactor_smooth _ hf s) hp (decay h hd s) 1 (by norm_num)
    ((e.conformalPerturbation_factorDecay _ hf s 1 (blend_decay A hg a c)).mono_order (by norm_num))
    q₀ _ (e.conformalPerturbation_radialFlux_limit _ hf s _ (flux A hg a c))
  refine ⟨q',?_,hm.trans hM⟩
  rw [he,hE,displacement]
  field_simp
  ring

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
