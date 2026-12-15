import JSPPenrose.FarFieldDyadRates

/-! A decay criterion uniform over the active closed unit balls in the asymptotic end. -/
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

omit [T2Space X] in
lemma test_bound (ξ : Ray d) (L : SpatialTangent ξ.base →L[ℝ] ℝ) :
    |L ξ.v| ≤ d.covectorNorm ξ.base L := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  have hv : ‖ξ.v‖ ≤ 1 := by
    have hh : inner ℝ ξ.v ξ.v ≤ 1 := ξ.unit
    rw [real_inner_self_eq_norm_sq] at hh
    nlinarith
  exact (L.le_opNorm ξ.v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)

variable [ConnectedSpace X]

lemma small (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty)
    (W : Weight e d) (hu : Rate (7/2) (u₀ ∘ χ))
    (hv : Rate (7/2) (fun z => d.covectorNorm (χ z) (L₀ (χ z))))
    (hφ : ∀ ξ : Ray d, φ (some ξ) = (u₀ ξ.base + L₀ ξ.base ξ.v)/W.forcing ξ.base) :
    SmallEnd φ := by
  let b := fun y => (|u₀ y| + d.covectorNorm y (L₀ y)) / W.forcing y
  have ha : Rate (7/2) (fun z => |u₀ (χ z)|) :=
    hu.dominated (Eventually.of_forall fun z => by simp)
  have ht : Tendsto b (cocompact X) (𝓝 0) :=
    (e.tendsto_cocompact_iff_coordinates d hd hc b 0).mpr
      ((ha.add hv).small W).tendsto_div_nhds_zero
  intro ε hε
  obtain ⟨K,hK,hh⟩ := mem_cocompact.mp (ht.eventually_lt_const hε)
  refine ⟨K,hK,?_⟩
  intro ξ hξ
  rw [hφ,abs_div,abs_of_pos (W.forcing_pos _)]
  have hlt : b ξ.base < ε := hh hξ
  exact le_trans (div_le_div_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add le_rfl (test_bound ξ _))) (W.forcing_pos _).le) hlt.le

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
