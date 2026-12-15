import JSPPenrose.NormalizeGreen

/-! Physical integral identity for any integrable divergence with a specified asymptotic density. -/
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


open AsymptoticEnd EndJet SmoothInitialData Asymptotics
variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {e : AsymptoticEnd X}
  {R : Potentials d}
local notation "𝐶" => e.toSmoothCoordinateChart
local notation "𝑢" => R.u ∘ e.chart.symm
local notation "𝑌" => e.toSmoothCoordinateChart.vectorInCoordinates R.Y
local notation "ρ" => e.toSmoothCoordinateChart.volumeDensity d
local notation "𝑔" => form e.toSmoothCoordinateChart d
local notation "𝑘" => tensorForm e.toSmoothCoordinateChart d


open Twist.FlatTest
variable [T2Space X]
attribute [local instance] normalMeasurable normalBorel

variable {V : SpatialVectorField X} {x₀ : X}
local notation "δ" => mvfderiv (I := 𝓡∂ 3)

variable [ConnectedSpace X]

lemma flux_integral (B : Twist.End e d) (hv : Regular V)
    (hb : ∀ x ∈ (𝓡∂ 3).boundary X, V x = 0)
    (hi : Integrable (d.vectorDivergence V) d.volume) :
    Tendsto (flux (density e d V)) atTop (𝓝 (∫ x, d.vectorDivergence V x ∂d.volume)) := by
  apply (integral_cut B.decay hi).congr'
  filter_upwards [large_cutoffs B.decay,eventually_gt_atTop (0:ℝ)] with L J hL
  have ht := cap_test hL
  have hs : Continuous (test e L) := (ht.reg J).continuous
  have hm : Integrable (fun x => test e L x * d.vectorDivergence V x) d.volume :=
    hi.bdd_mul hs.aestronglyMeasurable (Eventually.of_forall (test_norm e L))
  obtain ⟨hg,h⟩ := green e hv hb J hL B
  have hd : Integrable (fun x => δ (test e L) x (V x)) d.volume := by
    simpa only [Pi.sub_def,vectorGreenIntegrand,add_sub_cancel_right] using hg.sub hm
  unfold vectorGreenIntegrand at h
  rw [integral_add hd hm] at h
  rw [flux,integral_neg,← formula ht J hv]
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

omit [T2Space X] [ConnectedSpace X] in
lemma flux_congr {F G : E → E} (h : F =ᶠ[𝓕] G) : flux F =ᶠ[atTop] flux G := by
  filter_upwards [far _ h,eventually_gt_atTop (0:ℝ)] with L hh hL
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  dsimp only
  rcases lt_or_ge ‖z‖ L with hz|hz
  · rw [(cap_test hL).flat_zero hz,zero_apply,zero_apply]
  rw [show F z = G z from hh z hz]

theorem divergence_limit (B : Twist.End e d) (hv : Regular V)
    (hb : ∀ x ∈ (𝓡∂ 3).boundary X, V x = 0)
    (hi : Integrable (d.vectorDivergence V) d.volume)
    {F : E → E} (he : density e d V =ᶠ[𝓕] F) :
    Tendsto (flux F) atTop (𝓝 (∫ x, d.vectorDivergence V x ∂d.volume)) :=
  (flux_integral B hv hb hi).congr' (flux_congr he)

end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
