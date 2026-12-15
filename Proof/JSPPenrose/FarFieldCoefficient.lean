import JSPPenrose.FarFieldTimelike

/-! Recover the first coefficient of an exact polynomial from a joint first variation. -/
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

lemma fixed_point {S : Type*} [TopologicalSpace S] {x : S} {H₀ : ℝ → S → ℝ} {b : ℝ}
    (he : Change H₀ x b) : Tendsto (fun s => (H₀ s x - H₀ 0 x)/s) (𝓝[>] 0) (𝓝 b) :=
  he.limit.comp (tendsto_id.prodMk tendsto_const_nhds)

lemma coefficient {S : Type*} [TopologicalSpace S] {x : S} {H₀ : ℝ → S → ℝ} {b v u k : ℝ}
    (he : Change H₀ x b) (hp : ∀ s, H₀ s x = u + s*v + s^2*k) :
    b = v := by
  apply tendsto_nhds_unique (fixed_point he)
  have ht : Tendsto (fun s : ℝ => v + s*k) (𝓝[>] 0) (𝓝 v) := by
    simpa using ((show Continuous (fun s : ℝ => v + s*k) by fun_prop).continuousWithinAt
      (s:=Set.Ioi 0) (x:=0)).tendsto
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [hp,hp]
  have hn : s ≠ 0 := ne_of_gt hs
  field_simp
  ring

lemma family_data (k : Polynomial.Fields d 0 𝑳) :
    Polynomial.data k = 𝑫 := by
  funext s
  have hg : Polynomial.metric d 0 s = d.metric.inner := by
    funext y
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro u
    simp [Polynomial.metric_value k.metric_symm]
  have ht : Polynomial.tensor d 𝑳 s = (𝑫 s).secondFundamentalForm :=
    funext (EndStress.tensor Z d s)
  simp only [Polynomial.data,hg,ht]
  rfl

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
