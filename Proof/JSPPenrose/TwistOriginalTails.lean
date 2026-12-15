import JSPPenrose.TwistOriginalDecay

/-! Produce the corrected small end flux from first-order decay of the original lapse and shift. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

variable [T2Space X]
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

open scoped Develop.Instances
open AsymptoticEnd
variable {e : AsymptoticEnd X} {L : ℝ} {y : SpatialPoint} {p : X}

open Develop
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint

variable {ℓ : Λ}

variable {u : ℝ} {v : E}

omit [T2Space X] in
lemma Falloff.angular {f : E → Λ} (A : Falloff f ℓ) :
    Tendsto (fun y => firstWeight y • alt (fderiv ℝ f y)) (cocompact E) (𝓝 0) := by
  have h : Tendsto (fun y => firstWeight y • fderiv ℝ f y) (cocompact E) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply A.slope.congr'
    filter_upwards with y
    rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ firstWeight y from
      mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
  let L := flipₗᵢ ℝ E E ℝ
  have ht := h.sub ((L.continuous.tendsto _).comp h)
  rw [map_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards with y
  rw [Function.comp_apply,map_smul,alt,smul_sub]
  rfl

namespace StationaryEnd
variable [ConnectedSpace X] (A : StationaryEnd e R u v)
include A

theorem norm_limit : Tendsto R.N (cocompact X) (𝓝 1) := by
  apply (A.norm.limit.comp A.toEnd.escape).congr'
  filter_upwards [End.cover e] with x hx
  rw [Function.comp_apply,Function.comp_apply,e.chart.left_inv hx]

theorem time_limit : Tendsto R.u (cocompact X) (𝓝 u) := by
  apply (A.lapse.limit.comp A.toEnd.escape).congr'
  filter_upwards [End.cover e] with x hx
  rw [Function.comp_apply,Function.comp_apply,e.chart.left_inv hx]

theorem rates : Rates e R (euclidean E v) := by
  refine ⟨A.toEnd,A.norm_limit,A.time_limit.eventually_const_lt A.time,?_,
    A.form.angular.comp A.toEnd.escape⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (A.form.value.comp A.toEnd.escape).congr'
  filter_upwards with x
  rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ scale e x from Real.sqrt_nonneg _)]
  rfl

theorem tails (H : Equations R) : SmallTails R := A.rates.tails H

theorem zero (D : Conditions R) (hn : 0 < R.N x) : numerator R x = 0 :=
  D.zero e (A.tails D.toEquations) hn

end StationaryEnd
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
