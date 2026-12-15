import JSPPenrose.AMOuterNullChart

/-! Weighted end limits of the physical electric form and the covariant shift in null normalization. -/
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

lemma tensor_small (hd : e.HasRequiredDecay d) :
    Tendsto (fun y => firstWeight y • EndJet.tensorForm C d y) (cocompact E) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(EndJet.tensor_rates hd).1.def (half_pos hε),EndJet.large] with z hz he
  have hp : 0 < firstWeight z := EndJet.scale_pos (zero_lt_one.trans_le he)
  change ‖EndJet.tensorForm C d z‖ ≤ ε/2 * ‖(firstWeight z)⁻¹‖ at hz
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hp.le),← div_eq_mul_inv,le_div_iff₀ hp] at hz
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg hp.le,mul_comm]
  exact hz.trans_lt (half_lt_self hε)

structure Data (e : AsymptoticEnd X) (R : Potentials d) (u : ℝ) (v : E) : Prop
    extends End e d where
  lapse : Falloff (R.u ∘ e.chart.symm) u
  shift : Falloff (e.toSmoothCoordinateChart.vectorInCoordinates R.Y) v
  null : u^2 - ‖v‖^2 = 0

namespace Data
variable (A : Data e R u v)
include A

lemma original : Falloff (state e R) (euclidean E,u,v) :=
  (form_rates A.decay).prod (A.lapse.prod A.shift)

lemma norm : Falloff (R.N ∘ e.chart.symm) 0 := by
  have h := A.original.comp smooth_gap.contDiffAt
  have hz : gap (euclidean E,u,v) = 0 := by
    change u ^ 2 - inner ℝ v v = 0
    rw [real_inner_self_eq_norm_sq,A.null]
  rw [hz] at h
  exact h.congr ((far_target e).mono fun _ hy => gap_state hy)

lemma shiftForm : Falloff (SmoothFlow.dual C d R.Y) (euclidean E v) := by
  let P := fun z : State => z.1 z.2.2
  have hp : ContDiff ℝ 1 P := contDiff_fst.clm_apply (contDiff_snd.comp contDiff_snd)
  exact A.original.comp hp.contDiffAt

lemma field_small :
    Tendsto (fun y => firstWeight y • electricForm C R y) (cocompact E) (𝓝 0) := by
  have h₁ : Tendsto (fun y => firstWeight y • fderiv ℝ (R.u ∘ e.chart.symm) y)
      (cocompact E) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply A.lapse.slope.congr'
    filter_upwards with y
    rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ firstWeight y from
      mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
  have h₂ := limit_apply (tensor_small A.decay) A.shift.limit
  rw [zero_apply] at h₂
  have hh := h₁.add h₂
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards with y
  rw [electricForm,smul_add]
  rfl

end Data

end Null

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
