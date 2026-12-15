import JSPPenrose.BrayNullNormalize
import JSPPenrose.AMOuterNullLimits

/-! Decay of the squared electric field normalized by the squared lapse. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal
open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace NullKilling
variable (H : NullKilling R)
local notation "𝑢" => R.u x
local notation "𝑌" => R.Y x
local notation "𝑔" => d.metric.inner x
local notation "𝑘" => d.secondFundamentalForm x
local notation "𝑛" => normal R x
local notation "𝑊" => drift R x
local notation "𝑑𝑘" => d.secondFundamentalDerivative x
local notation "𝑩" => d.connection (normal R) x
local notation "𝑫" => d.connection (drift R) x
variable {v b : SpatialTangent x}

open Develop
open scoped Develop.Instances
variable {e : AsymptoticEnd X} {w : SpatialPoint}
local notation "E" => SpatialPoint
local notation "C" => e.toSmoothCoordinateChart

lemma data (hN : ∀ x, R.N x = 0)
    (A : End e d) (hf : Falloff (R.u ∘ e.chart.symm) 1)
    (hw : Falloff ((C).vectorInCoordinates R.Y) w) :
    Null.Data e R 1 w := by
  refine ⟨A,hf,hw,?_⟩
  have h : Falloff (state e R) (euclidean E,1,w) :=
    (form_rates A.decay).prod (hf.prod hw)
  have ht : Tendsto (gap ∘ state e R) (cocompact E) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [far_target e] with y hy
    rw [Function.comp_apply,gap_state hy,hN]
  have he := tendsto_nhds_unique (h.comp smooth_gap.contDiffAt).limit ht
  change (1:ℝ)^2 - inner ℝ w w = 0 at he
  rwa [real_inner_self_eq_norm_sq] at he

lemma field_limit (A : Null.Data e R 1 w) :
    Tendsto (Null.electricForm C R) (cocompact E) (𝓝 0) := by
  have hh := A.field_small.norm
  rw [norm_zero] at hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' _ _ hh
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with y hy
  have hm : 1 ≤ firstWeight y :=
    one_le_mul_of_one_le_of_one_le hy (Real.one_le_sqrt.mpr hy)
  rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans hm)]
  exact le_mul_of_one_le_left (norm_nonneg _) hm

lemma lift_electric (R : Potentials d) {c : SmoothCoordinateChart X} (hx : x ∈ c.chart.source) :
    (form c d (c.chart x)).inverse (Null.electricForm c R (c.chart x)) =
      push c x (electric R x) := by
  apply (form_inverse c d (c.chart.map_source hx)).inverse_apply_eq.mpr
  ext v
  obtain ⟨t,ht⟩ := (c.chartDifferential_isInvertible hx).surjective v
  rw [← show push c x t = v from ht,Null.electric_push c R hx,push_metric c d hx]

lemma decay [T2Space X] [ConnectedSpace X] (A : Null.Data e R 1 w) :
    Tendsto (strength R) (cocompact X) (𝓝 0) := by
  have ht : Tendsto R.u (cocompact X) (𝓝 1) := by
    apply (A.lapse.limit.comp A.toEnd.escape).congr'
    filter_upwards [End.cover e] with x hx
    rw [Function.comp_apply,Function.comp_apply,e.chart.left_inv hx]
  have hf := (field_limit A).comp A.toEnd.escape
  have hl := limit_apply hf (limit_apply A.toEnd.inverse hf)
  rw [zero_apply] at hl
  have hs := ((ht.inv₀ one_ne_zero).pow 2).mul hl
  rw [mul_zero] at hs
  apply hs.congr'
  filter_upwards [End.cover e] with x hx
  change (R.u x)⁻¹ ^ 2 *
    Null.electricForm C R ((C).chart x)
      ((form C d ((C).chart x)).inverse (Null.electricForm C R ((C).chart x))) =
      d.metric.inner x ((R.u x)⁻¹ • electric R x) ((R.u x)⁻¹ • electric R x)
  rw [lift_electric R (c:=C) hx,Null.electric_push C R hx,
    map_smul (d.metric.inner x),smul_apply,map_smul,smul_eq_mul,smul_eq_mul]
  ring

end NullKilling

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

