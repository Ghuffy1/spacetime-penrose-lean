import JSPPenrose.FarFieldBounded

/-! Global bounds and uniform vanishing at infinity of both active charge samples. -/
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
    {φ : Slots d → ℝ}
open Separation

variable [ConnectedSpace X]

include h hg in
theorem charge_samples (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty)
    (W : Weight e d) :
    SmallEnd (dyadSample d W.forcing Z) ∧ Bdd (dyadSample d W.forcing Z) ∧
    SmallEnd (confSample d W.forcing g) ∧ Bdd (confSample d W.forcing g) := by
  have hv := dyad_small h hd hc W
  have hs := coulomb_small hg hd hc W
  have hw := W.forcing_smooth.continuous
  obtain ⟨h₁,h₂⟩ := conf_reg d hg.smooth
  exact ⟨hv,sample_bounded d hw W.forcing_pos (dyad_time Z d) (dyad_space Z d) hv,
    hs,sample_bounded d hw W.forcing_pos h₁ h₂ hs⟩

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
