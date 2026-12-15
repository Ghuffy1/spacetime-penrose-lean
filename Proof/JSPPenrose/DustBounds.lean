import JSPPenrose.DustVacuum

/-! Bounds on the regularized matter terms uniform over the entire active fiber. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

namespace Dust
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000
open ContinuousLinearMap
variable {ε : ℝ} {u v : SpatialTangent x}
local notation "μ" => d.intrinsicEnergyDensity
local notation "J" => d.momentumCovector

variable (hd : d.SatisfiesDominantEnergyCondition)
local notation "j" => current d
local notation "K" => d.secondFundamentalForm
local notation "N" => d.intrinsicTensorNormSq d.secondFundamentalForm
local notation "L" => d.tangentNorm

include hd

omit [T2Space X] in
lemma weighted (he : 0 < ε) (x : X) : 0 < μ x + ε :=
  add_pos_of_nonneg_of_pos (density_nonneg hd x) he

omit [T2Space X] in
lemma transport_bound (he : 0 < ε) (x : X) :
    |δ μ x (j x) / (μ x + ε)| ≤ L x (d.gradient μ x) := by
  rw [← d.gradient_pairing,d.metric.symm,current_pair,abs_div,abs_of_pos (weighted hd he x)]
  apply (div_le_iff₀ (weighted hd he x)).mpr
  exact (bound_momentum hd _).trans (by rw [mul_comm]; gcongr <;>
    first | exact d.tangentNorm_nonneg _ _ | linarith)

omit [T2Space X] hd in
lemma tensor_bound (z : Ray d) : |K z.base z.v z.v| ≤ Real.sqrt (N z.base) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  have hv : ‖z.v‖ ≤ 1 := by
    have h := z.unit
    change inner ℝ z.v z.v ≤ 1 at h
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith
  have hh := (K z.base z.v).le_opNorm z.v
  rw [Real.norm_eq_abs] at hh
  exact (hh.trans (mul_le_of_le_one_right (norm_nonneg _) hv)).trans
    ((MetricContraction.norm_apply_le_sqrt_normSq _ _).trans
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) hv))

lemma shape_bound (z : Ray d) :
    |J z.base (shape d z.base z.v)| ≤ μ z.base * Real.sqrt (N z.base) := by
  rw [← current_pair,d.metric.symm,shape_pair,current_active hd z,map_smul,smul_eq_mul,
    abs_mul,abs_neg,abs_of_nonneg (density_nonneg hd _)]
  exact mul_le_mul_of_nonneg_left (tensor_bound z) (density_nonneg hd _)

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
