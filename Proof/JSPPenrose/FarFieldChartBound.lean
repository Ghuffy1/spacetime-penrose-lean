import JSPPenrose.FarFieldSamples

/-! Local boundedness of an active scalar and covector sample up to the boundary. -/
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

lemma local_bound (d : SmoothInitialData X) (hw : Continuous w) (hpos : ∀ y, 0 < w y)
    (ha : C∞ u₀) (hv : smoothCovector L₀) (y : X) :
    ∃ b : X → ℝ, Continuous b ∧ ∀ᶠ x in 𝓝 y,
      ∀ ξ : Ray d, ξ.base = x → |Moments.sample d w u₀ L₀ (some ξ)| ≤ b x := by
  obtain ⟨U⟩ := Moments.Local.window y
  let B (i : I₃) (x : X) := |L₀ x (U.dual d i x)| * (1 + pair d (U.field i) (U.field i) x)
  have hB (i : I₃) : Continuous (B i) :=
    (hv _ (U.dual_reg d i)).continuous.abs.mul
      (continuous_const.add (pair_reg d (U.field_reg i) (U.field_reg i)).continuous)
  refine ⟨fun x => (|u₀ x| + ∑ i, B i x) / w x,?_,?_⟩
  · exact (ha.continuous.abs.add (continuous_finsetSum _ fun i _ => hB i)).div hw (fun y => (hpos y).ne')
  filter_upwards [U.near] with x hx ξ he
  subst x
  simp only [Moments.sample,Moments.test,one_mul,abs_div,abs_of_pos (hpos _)]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) (hpos _).le
  rw [← hx.covector d ξ.v (L₀ ξ.base)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (Moments.Local.Window.contraction_bound _ _) (abs_nonneg _)

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
