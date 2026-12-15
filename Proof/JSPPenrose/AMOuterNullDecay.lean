import JSPPenrose.AMOuterNullLimits
import JSPPenrose.AMOuterNullScaled

/-! Cancellation of the order r⁻³ᐟ² flux leaves a vanishing rescaled flux. -/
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

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 105000



local notation "ι₃" => (𝓡∂ 3)
local notation "ι₁" => 𝓘(ℝ,ℝ)
local notation "∂₃" => mvfderiv (I:=𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
variable {e : AsymptoticEnd X} {L : ℝ} {y : E} {p : X}
    {ℓ : Λ} {u : ℝ} {v : E}

namespace Null

open scoped Develop.Instances
open Develop
local notation "C" => e.toSmoothCoordinateChart

lemma response_limit {α : Type*} {l : Filter α} {U N : α → ℝ} {B F : α → Λ}
    {Z : α → E} {D : α → Develop.Form E} {u : ℝ} {b : Λ}
    (hu : Tendsto U l (𝓝 u)) (hb : Tendsto B l (𝓝 b))
    (hf : Tendsto F l (𝓝 0)) (hd : Tendsto D l (𝓝 0))
    (hz : Tendsto Z l (𝓝 0)) (hn : Tendsto N l (𝓝 0)) :
    Tendsto (fun a => response (U a) (B a) (F a) (D a) (Z a) (N a)) l (𝓝 0) := by
  have h1 := (limit_apply hf hz).smul hb
  have h2 := (limit_apply hb hz).smul hf
  have h3 := (hu.div_const 2).smul (limit_apply hd hz)
  have ht := (((h1.sub h2).sub h3).add (hn.smul hf))
  simp only [map_zero,zero_apply,smul_zero,zero_smul,add_zero,sub_zero] at ht
  exact ht

namespace Data
variable [T2Space X] [ConnectedSpace X] (A : Data e R u v)
include A

theorem norm_limit : Tendsto R.N (cocompact X) (𝓝 0) := by
  apply (A.norm.limit.comp A.toEnd.escape).congr'
  filter_upwards [End.cover e] with x hx
  rw [Function.comp_apply,Function.comp_apply,e.chart.left_inv hx]

theorem time_limit : Tendsto R.u (cocompact X) (𝓝 u) := by
  apply (A.lapse.limit.comp A.toEnd.escape).congr'
  filter_upwards [End.cover e] with x hx
  rw [Function.comp_apply,Function.comp_apply,e.chart.left_inv hx]

lemma shift_scaled :
    Tendsto (fun x => rootRadius (e.chart x) •
      (SmoothFlow.dual C d R.Y (e.chart x) - euclidean E v)) (cocompact X) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (A.shiftForm.value.comp A.toEnd.escape).congr'
  filter_upwards with x
  rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ rootRadius _ from Real.sqrt_nonneg _)]
  rfl

lemma norm_scaled :
    Tendsto (fun x => rootRadius (e.chart x) * R.N x) (cocompact X) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (A.norm.value.comp A.toEnd.escape).congr'
  filter_upwards [End.cover e] with x hx
  simp only [Function.comp_apply,e.chart.left_inv hx,sub_zero,norm_mul,
    Real.norm_of_nonneg (show 0 ≤ rootRadius (e.chart x) from Real.sqrt_nonneg _)]

theorem vanishing : Tendsto (rescaled e R (euclidean E v)) (cocompact X) (𝓝 0) := by
  have hℓ : Tendsto (fun _ : X => euclidean E v) (cocompact X) (𝓝 (euclidean E v)) :=
    tendsto_const_nhds
  have hz := limit_apply A.toEnd.inverse (A.shift_scaled.sub (A.norm_scaled.smul hℓ))
  simp only [zero_smul,sub_zero,map_zero] at hz
  have ht := response_limit A.time_limit (A.shiftForm.limit.comp A.toEnd.escape)
    (A.field_small.comp A.toEnd.escape) (A.shiftForm.angular.comp A.toEnd.escape)
    hz A.norm_scaled
  have hh := limit_apply A.toEnd.inverse ht
  rw [map_zero] at hh
  have hn := (A.norm_limit.add_const 1).inv₀ (by norm_num)
  have hv := hn.smul hh
  rw [smul_zero] at hv
  exact hv

theorem decay_flux (H : Equations R) : SmallFlux e R (euclidean E v) := by
  intro δ hδ
  have ht := A.vanishing.norm
  rw [norm_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hδ),End.cover e] with x he hx
  intro v hv
  rw [rescaled_eq H hx hv,norm_smul,Real.norm_of_nonneg (sq_nonneg _)] at he
  exact he.le

end Data

end Null

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
