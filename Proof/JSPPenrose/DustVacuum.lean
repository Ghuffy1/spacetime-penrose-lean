import JSPPenrose.DustMomentum
import JSPPenrose.FeasibleScore

/-! In the interior, both the energy gradient and the full covariant derivative of momentum vanish wherever the energy density is zero. -/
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
include hd

omit [T2Space X] in
lemma density_nonneg (x : X) : 0 ≤ μ x := d.intrinsicEnergyDensity_nonneg x (hd x)

omit [T2Space X] in
lemma bound_momentum (v : SpatialTangent x) : |J x v| ≤ μ x * d.tangentNorm x v :=
  (d.abs_momentumCovector_apply_le x v).trans (mul_le_mul_of_nonneg_right (hd x)
    (d.tangentNorm_nonneg _ _))

variable (hi : x ∈ (𝓡∂ 3).interior X) (h0 : d.intrinsicEnergyDensity x = 0)
include hi h0

omit [T2Space X] in
lemma density_zero : δ μ x = 0 := by
  have hm : IsLocalMin μ x :=
    Eventually.of_forall fun y => h0.trans_le (density_nonneg hd y)
  exact mvfderiv_eq_zero_at_interior_minimum μ
    ((d.intrinsicEnergyDensity_smooth _).mdifferentiableAt (by simp)) hi hm

lemma vacuum : d.connection (current d) x = 0 := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  apply ContinuousLinearMap.ext
  intro u
  rw [zero_apply]
  apply ext_inner_right ℝ
  intro v
  rw [inner_zero_left]
  change d.metric.inner x _ v = 0
  by_cases hv : v = 0
  · rw [hv,map_zero]
  have hz : J x (Feasible.unitAt d x v) = 0 := by
    have hh := bound_momentum hd (Feasible.unitAt d x v)
    rw [h0,zero_mul,abs_nonpos_iff] at hh
    exact hh
  let z : Ray d := ⟨x,_,(Feasible.unit_sq d hv).le,by rw [h0,hz,zero_add]⟩
  have hh := current_active_derivative hd z hi u
  change d.metric.inner x (d.connection (current d) x u) (Feasible.unitAt d x v) = - δ μ x u at hh
  rw [Feasible.unitAt,map_smul,smul_eq_mul,density_zero hd hi h0,zero_apply,neg_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (Feasible.length_pos d hv).ne')

lemma divergence_zero : d.vectorDivergence (current d) x = 0 := by
  rw [vectorDivergence,vacuum hd hi h0]
  exact map_zero _

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
