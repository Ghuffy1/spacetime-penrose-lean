import JSPPenrose.FarFieldChargeTests
import JSPPenrose.LocalConstraintIdentity

/-! Uniform strict energy for paths that agree with the exterior model away from a fixed compact set. -/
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

variable {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)} {β : Boost} {s : ℝ}
local notation "𝑢" => blend A g
local notation "𝑪" => model Z d

open Moments Moments.Velocity Moments.Velocity.Directions Separation
variable [T2Space X] [ConnectedSpace X] {D₀ : ℝ → SmoothInitialData X}
  {φ : Slots d → ℝ}

/-- One fixed compact set works for all small parameters. -/
def Follows (D₀ : ℝ → SmoothInitialData X) (Z : Dyads X) (d : SmoothInitialData X)
    (hf : C∞ f) :=
  ∃ K : Set X, IsCompact K ∧
    ∀ᶠ s : ℝ in 𝓝 0, ∃ hp : ∀ y, 0 < 1+s*f y, ∀ y ∉ K, SameNear (D₀ s) (model Z d hf s hp) y

include h in
lemma tail (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty)
    (hdec : d.SatisfiesDominantEnergyCondition)
    (hm : Follows D₀ Z d (blend_reg A hg a c)) (hφ : φ none = 8*a) : TailStrict D₀ φ := by
  intro hp
  have ha : 0 < a := by linarith
  obtain ⟨K,hK,he⟩ := hm
  obtain ⟨r,hr,hr'⟩ := ((eventually_ge_atTop e.radius).and (far _ (strict h A hg hd hdec ha c))).exists
  refine ⟨K ∪ (e.outerTail r)ᶜ,hK.union (e.isCompact_compl_outerTail d hd hc hr),?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    (show ∀ᶠ s : ℝ in 𝓝 0, s ≤ 1 from ge_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds] with s hs h₀ h₁ y hy
  obtain ⟨hp',hj⟩ := hs
  obtain ⟨hk,ht⟩ := not_or.mp hy
  obtain ⟨z,hz,rfl⟩ := (show y ∈ e.outerTail r from not_not.mp ht)
  obtain ⟨hm₀,hm₁⟩ := (hj _ hk).constraints
  rw [StrictAt,hm₀,hm₁]
  exact hr' z (show r < ‖z‖ from hz).le s h₀ h₁ hp'

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
