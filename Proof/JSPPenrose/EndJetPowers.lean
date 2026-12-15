import JSPPenrose.EndJetWeights
import JSPPenrose.TwistMetricRates

/-! The original metric and second fundamental form have the two little-oh rates required by the coordinate system. -/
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

omit [NormedSpace ℝ G] in
lemma power {p q : ℝ} (hq : 1/2 < q)
    (ha : ∀ᶠ z in 𝓕, 0 < a z ∧ a z = ‖z‖ ^ (- (p + 1/2)))
    (hb : ∀ᶠ z in 𝓕, ‖f z‖ ≤ C * ‖z‖ ^ (-(p+q))) :
    f =o[𝓕] a := by
  have ht : Tendsto (fun y : E => C * ‖y‖ ^ (-(q-1/2))) 𝓕 (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using ((tendsto_rpow_neg_atTop (sub_pos.mpr hq)).comp
      (show Tendsto (fun z : E => ‖z‖) 𝓕 atTop from tendsto_norm_cocompact_atTop)).const_mul C
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [large,ha,hb,ht.eventually_lt_const hc] with z hz hf hb he
  have hp := zero_lt_one.trans_le hz
  rw [Real.norm_of_nonneg hf.1.le]
  apply hb.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he.le hf.1.le)
  rw [hf.2,mul_assoc,← Real.rpow_add hp,show -(q-1/2) + -(p+1/2) = -(p+q) by ring]

lemma low_power : ∀ᶠ z in 𝓕, 0 < low z ∧ low z = ‖z‖ ^ (- ((1:ℝ)+1/2)) := by
  filter_upwards [large] with z hz
  have hp := zero_lt_one.trans_le hz
  rw [low,scale,Real.sqrt_eq_rpow,Real.rpow_neg hp.le,Real.rpow_add hp,Real.rpow_one]
  exact ⟨by positivity,rfl⟩

lemma high_power : ∀ᶠ z in 𝓕, 0 < high z ∧ high z = ‖z‖ ^ (- ((2:ℝ)+1/2)) := by
  filter_upwards [large,low_power] with z hz h
  have hp := zero_lt_one.trans_le hz
  refine ⟨div_pos h.1 hp,?_⟩
  rw [high,h.2,show -((2:ℝ)+1/2) = -(1+1/2)-1 by ring,Real.rpow_sub hp,Real.rpow_one]

lemma metric_second (hd : e.HasRequiredDecay d) :
    D (D (e.metricInCoordinates d)) =o[𝓕] high := by
  obtain ⟨q,hq,⟨C,_,r,_,hb⟩,_⟩ := hd
  apply power (f := D (D (e.metricInCoordinates d))) (C := C) hq high_power
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop r] with y hy
  have h := hb 2 (by decide) y hy
  rw [show 2 = 1+1 from rfl,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
  have he : D (fun x => e.metricInCoordinates d x - 1) = D (e.metricInCoordinates d) := by
    ext1 x
    rw [fderiv_sub_const]
  rw [he] at h
  simpa only [Nat.cast_add,Nat.cast_one,
    show q+(1+1) = 2+q by ring] using h

lemma tensor_first (hd : e.HasRequiredDecay d) :
    e.tensorInCoordinates d =o[𝓕] low ∧ D (e.tensorInCoordinates d) =o[𝓕] high := by
  obtain ⟨q,hq,_,⟨C,_,r,_,hb⟩⟩ := hd
  constructor
  · apply power (C := C) hq low_power
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop r] with y hy
    simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero,add_comm q (1:ℝ)] using hb 0 (by decide) y hy
  apply power (C := C) hq high_power
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop r] with y hy
  simpa only [norm_iteratedFDeriv_one,Nat.cast_one,show q+1+1 = 2+q by ring] using hb 1 (by decide) y hy

end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
