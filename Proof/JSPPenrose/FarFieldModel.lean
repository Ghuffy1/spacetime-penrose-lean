import JSPPenrose.FarFieldTransfer

/-! The mixed path preserves completeness, decay and integrability of both constraints. -/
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

variable [T2Space X] [ConnectedSpace X]
attribute [local instance] Separation.cutMeasurable Separation.cutBorel

def model (Z : Dyads X) (d : SmoothInitialData X)
    (hf : C∞ f) (s : ℝ) (hp : ∀ y, 0 < 1+s*f y) :=
  (Z.family d s).conformal (fun y => 1+s*f y) (affineConformalFactor_smooth f hf s) hp

omit [T2Space X] [ConnectedSpace X] in
include h in
lemma model_decay (hd : e.HasRequiredDecay d) (hf : C∞ f)
    (hdec : DerivativeDecay 2 1 (f ∘ χ)) (s : ℝ) (hp : ∀ y, 0 < 1+s*f y) :
    e.HasRequiredDecay (model Z d hf s hp) :=
  e.hasRequiredDecay_conformal _ _ _ _ (decay h hd s) 1 (by norm_num)
    (e.conformalPerturbation_factorDecay f hf s 1 hdec)

include h in
lemma model_complete (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty)
    (hcom : d.IsComplete) (hf : C∞ f)
    (hdec : DerivativeDecay 2 1 (f ∘ χ)) (s : ℝ) (hp : ∀ y, 0 < 1+s*f y) :
    (model Z d hf s hp).IsComplete :=
  e.isComplete_conformal_of_factorDecay (𝑫 s) _ _ _ (decay h hd s) hc one_pos
    (e.conformalPerturbation_factorDecay f hf s 1 hdec) hcom

include h in
theorem integrable (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty)
    (hi : d.HasIntegrableConstraints) (a c : ℝ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hp : ∀ y, 0 < 1+s*blend A g a c y) :
    (model Z d (blend_reg A hg a c) s hp).HasIntegrableConstraints := by
  have he := model_decay h hd (blend_reg A hg a c) (blend_decay A hg a c) s hp
  refine integrable_transfer he hc
    (fun z => 64 * total d (χ z) + (576 + 256*‖a‖)*A.forcing (χ z)) ?_
    ((total_bound h A hg hd a c).mono fun _ hz => hz s hs hs' hp)
  filter_upwards [integrable_total hd hi,integrable_forcing A.toWeight] with r h₀ h₁
  exact (h₀.const_mul 64).add (h₁.const_mul _)

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
