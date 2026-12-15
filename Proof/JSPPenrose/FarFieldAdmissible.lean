import JSPPenrose.FarFieldFollow

/-! Completeness, decay, integrability and exact charges survive a uniform compact modification. -/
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

include h in
theorem admissible (hc : d.IsComplete) (hd : e.HasRequiredDecay d) (hi : d.HasIntegrableConstraints)
    (hb : e.compactSet.Nonempty) (hq : ‖q.momentum‖ < q.energy) (β : Boost)
    (hm : Follows D₀ Z d (blend_reg A hg a c)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), (D₀ s).IsComplete ∧ e.HasRequiredDecay (D₀ s) ∧
      (D₀ s).HasIntegrableConstraints ∧
      ∃ q' : ADMCharges (e.metricInCoordinates (D₀ s)) (e.tensorInCoordinates (D₀ s)),
        ‖q'.momentum‖ < q'.energy ∧
        supportEnergy β q' = supportEnergy β q + s * price A β a c p := by
  obtain ⟨K,hK,he⟩ := hm
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    (show ∀ᶠ s : ℝ in 𝓝 0, s ≤ 1 from ge_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds,
    (admissible_charge h A hg hd hq β a c).filter_mono nhdsWithin_le_nhds]
    with s hs h₀ h₁ hq'
  obtain ⟨hp,hj⟩ := hs
  let N := 𝑪 (blend_reg A hg a c) s hp
  have hN := model_decay h hd (blend_reg A hg a c) (blend_decay A hg a c) s hp
  have hC := model_complete h hd hb hc (blend_reg A hg a c) (blend_decay A hg a c) s hp
  have hI := integrable h A hg hd hb hi a c (show 0 < s from h₀).le h₁ hp
  obtain ⟨q₀,ht,hp'⟩ := hq' hp
  have hM (y : X) (hy : y ∉ K) : (D₀ s).metric.inner y = N.metric.inner y :=
    (hj y hy).metric.self_of_nhds
  have hT (y : X) (hy : y ∉ K) : (D₀ s).secondFundamentalForm y = N.secondFundamentalForm y :=
    (hj y hy).tensor.self_of_nhds
  exact ⟨isComplete_of_eq_off_compact N (D₀ s) hK (fun y hy => (hM y hy).symm) hC,
    e.hasRequiredDecay_of_eq_off_compact N _ hN hK hM hT,
    e.hasIntegrableConstraints_of_eq_off_compact N _ hN hb hI hK hM hT,
    e.chargesOfEqOffCompact N _ hN hK hM hT q₀,ht,hp'⟩

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
