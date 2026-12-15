import JSPPenrose.FarFieldChartBound

/-! A smooth active sample vanishing at the end is bounded over all slots. -/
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

lemma sample_bounded (d : SmoothInitialData X) (hw : Continuous w) (hpos : ∀ y, 0 < w y)
    (ha : C∞ u₀) (hv : smoothCovector L₀) (hs : SmallEnd (Moments.sample d w u₀ L₀)) :
    Bdd (Moments.sample d w u₀ L₀) := by
  obtain ⟨K,hK,hk⟩ := hs 1 one_pos
  have h : ∀ᶠ p : ℝ × X in (atTop ×ˢ 𝓝ˢ K),
      ∀ ξ : Ray d, ξ.base = p.2 → |Moments.sample d w u₀ L₀ (some ξ)| ≤ p.1 := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro y _
    obtain ⟨b,hb,h₀⟩ := local_bound d hw hpos ha hv y
    have h₁ := hb.continuousAt.eventually_lt_const (lt_add_one (b y))
    filter_upwards [tendsto_snd.eventually h₀,tendsto_snd.eventually h₁,
      tendsto_fst.eventually (eventually_ge_atTop (b y+1))] with q hq hq' hq'' ξ hξ
    exact (hq ξ hξ).trans (hq'.le.trans hq'')
  obtain ⟨C,hC,hh⟩ := ((eventually_ge_atTop (1:ℝ)).and h.curry).exists
  refine ⟨C,?_⟩
  rintro (_|ξ)
  · change |(0:ℝ)| ≤ C
    simpa using zero_le_one.trans hC
  by_cases hx : ξ.base ∈ K
  · exact hh.self_of_nhdsSet _ hx ξ rfl
  exact (hk ξ hx).trans hC

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
