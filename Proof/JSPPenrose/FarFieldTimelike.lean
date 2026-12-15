import JSPPenrose.FarFieldCharges

/-! The varied ADM vector remains timelike and gives the exact supporting energy. -/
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

lemma timelike (hq : ‖q.momentum‖ < q.energy) (a c : ℝ) (p : E) :
    ∀ᶠ s : ℝ in 𝓝 0, ‖q.momentum + s • ((1/2:ℝ) • p)‖ <
      q.energy + s * displacement A a c := by
  have h : Continuous (fun s : ℝ => ‖q.momentum + s • ((1/2:ℝ) • p)‖) := by fun_prop
  have k : Continuous (fun s : ℝ => q.energy + s * displacement A a c) := by fun_prop
  exact (isOpen_lt h k).mem_nhds (by simpa using hq)

include h in
theorem admissible_charge (hd : e.HasRequiredDecay d) (hq : ‖q.momentum‖ < q.energy)
    (β : Boost) (a c : ℝ) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ hp : ∀ y, 0 < 1+s*𝑢 a c y,
    ∃ q' : ADMCharges (e.metricInCoordinates (𝑪 (blend_reg A hg a c) s hp))
      (e.tensorInCoordinates (𝑪 (blend_reg A hg a c) s hp)),
      ‖q'.momentum‖ < q'.energy ∧ supportEnergy β q' = supportEnergy β q + s * price A β a c p := by
  filter_upwards [timelike A hq a c p] with s hs hp
  obtain ⟨q',he,hm⟩ := charges h A hg hd q a c s hp
  refine ⟨q',by rwa [he,hm],?_⟩
  rw [supportEnergy,supportEnergy,he,hm,inner_add_right,real_inner_smul_right,
    price,Potential.price,displacement]
  ring

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
