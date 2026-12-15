import JSPPenrose.FarFieldLinear

/-! Superpose the positive potential and the Coulomb direction, keeping the exact forcing. -/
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

def blend (A : Potential e d) (g : X → ℝ) (a c : ℝ) : X → ℝ :=
  fun x => a * A.φ x + c * g x

lemma scale_decay (hf : C∞ f) (h : DerivativeDecay 2 1 (f ∘ χ)) (a : ℝ) :
    DerivativeDecay 2 1 (fun z => a * f (χ z)) := by
  refine h.const_smul a e.radius fun z hz => ?_
  have ht : z ∈ e.chart.target := by rw [e.chart_target]; exact hz
  exact (𝐶.scalar_contDiffAt _ hf ht).of_le (by simp)

include hg

lemma blend_reg (a c : ℝ) : C∞ (blend A g a c) :=
  (contMDiff_const.mul A.reg).add (contMDiff_const.mul hg.smooth)

lemma blend_decay (a c : ℝ) : DerivativeDecay 2 1 (blend A g a c ∘ χ) := by
  refine (scale_decay A.reg A.decay a).add (scale_decay hg.smooth (scalar_decay hg) c) e.radius ?_ ?_
  · intro z hz
    have ht : z ∈ e.chart.target := by rw [e.chart_target]; exact hz
    exact contDiffAt_const.mul ((𝐶.scalar_contDiffAt _ A.reg ht).of_le (by simp))
  intro z hz
  have ht : z ∈ e.chart.target := by rw [e.chart_target]; exact hz
  exact contDiffAt_const.mul ((𝐶.scalar_contDiffAt _ hg.smooth ht).of_le (by simp))

lemma blend_laplace (a c : ℝ) :
    ∀ᶠ z in 𝓕, d.laplacian (blend A g a c) (χ z) =
      -(a * (A.cost (χ z) + A.forcing (χ z))) + c * coordinateLaplacian 𝒈 coulomb z := by
  filter_upwards [hg.germ,far_target e] with z hz ht
  unfold blend
  rw [laplace_sum d A.reg hg.smooth ht,
    e.laplacian_eq_coordinates _ _ hg.smooth ht,coordinateLaplacian_congr_of_eventuallyEq _ hz]
  have hs : d.laplacian A.φ (χ z) + (A.cost (χ z) + A.forcing (χ z)) = 0 := A.equation _
  linear_combination a * hs

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
