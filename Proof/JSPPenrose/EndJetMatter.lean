import JSPPenrose.EndJetRicci
import JSPPenrose.MomentumIntegrability
import JSPPenrose.LocalCoordinateScalarCurvature

/-! Little-oh rates for the trace, energy density and dominant momentum on the original end. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.EndJet
open SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 155000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
variable {x y z v w : E} {r t s ε A C : ℝ}
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {F : E → P}


open Asymptotics
local notation "𝓕" => cocompact SpatialPoint
variable {f : E → G} {a b : E → ℝ}

open AsymptoticEnd Matrix
open scoped Matrix.Norms.Elementwise
variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {e : AsymptoticEnd X}
  {R : Potentials d}

local notation "B" => Develop.Form SpatialPoint
variable {c : SmoothCoordinateChart X}


local notation "I₃" => SpatialIndex


local notation "𝑔" => e.metricInCoordinates d
local notation "𝑘" => e.tensorInCoordinates d
local notation "𝐶" => e.toSmoothCoordinateChart

lemma inverse_bound (hd : e.HasRequiredDecay d) :
    ∀ᶠ z in 𝓕, ‖(𝑔 z)⁻¹‖ ≤ 2 := by
  obtain ⟨_,_,_,_,r,_,_,hb⟩ := e.exists_connection_derivative_decay d hd
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop r] with z hz
  exact (hb z hz).1

lemma inverse_entry (hd : e.HasRequiredDecay d) (i j : I₃) :
    (fun z => (𝑔 z)⁻¹ i j) =O[𝓕] fun _ => (1:ℝ) := by
  apply IsBigO.of_bound 2
  filter_upwards [inverse_bound hd] with z hz
  rw [norm_one,mul_one]
  exact (Matrix.norm_apply_le_norm _).trans hz

lemma trace_rate (hd : e.HasRequiredDecay d) :
    JSPPenrose.tensorTrace 𝑔 𝑘 =o[𝓕] low := by
  apply IsBigO.trans_isLittleO _ (tensor_first hd).1
  apply IsBigO.of_bound 18
  filter_upwards [inverse_bound hd] with z hz
  exact (norm_tensorTrace_le _ _ _).trans (mul_le_mul_of_nonneg_right
    (by linarith only [hz]) (norm_nonneg _))

lemma square_rate (hd : e.HasRequiredDecay d) :
    JSPPenrose.tensorNormSq 𝑔 𝑘 =o[𝓕] high := by
  have h := (tensor_first hd).1.norm_left
  refine IsBigO.trans_isLittleO ?_ (small_square h h)
  apply IsBigO.of_bound 324
  filter_upwards [inverse_bound hd] with z hz
  rw [Real.norm_of_nonneg (show 0 ≤ ‖𝑘 z‖ * ‖𝑘 z‖ by positivity),← sq]
  refine (norm_tensorNormSq_le _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  nlinarith only [hz,norm_nonneg ((𝑔 z)⁻¹)]

lemma energy (hd : e.HasRequiredDecay d) : energyDensity 𝑔 𝑘 =o[𝓕] high := by
  have h : coordinateScalarCurvature 𝑔 =o[𝓕] high :=
    small_sum fun i => small_sum fun j => unit_mul (inverse_entry hd i j) (ricci_decay hd i j)
  have ht := trace_rate hd
  have he := ((h.add (small_square ht ht)).sub (square_rate hd)).const_mul_left (1/2)
  exact he.congr_left fun z => by unfold energyDensity; ring

lemma momentum (hd : e.HasRequiredDecay d)
    (ha : ∀ x, d.intrinsicDominantEnergyAt x) (i : I₃) :
    (fun z => momentumDensity 𝑔 𝑘 z i) =o[𝓕] high := by
  apply IsBigO.trans_isLittleO _ (energy hd)
  apply IsBigO.of_bound 2
  obtain ⟨r,_,hr⟩ := e.exists_radius_metric_norm_bound d hd
  filter_upwards [Twist.far_target e,tendsto_norm_cocompact_atTop.eventually_gt_atTop r] with z hz h
  refine (e.norm_momentumDensity_le_intrinsic d hz (hr z h) i).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (Real.le_norm_self _)
  refine le_trans ?_ (e.toSmoothCoordinateChart.intrinsicEnergyDensity_eq_coordinates d hz).le
  exact ha _

end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
