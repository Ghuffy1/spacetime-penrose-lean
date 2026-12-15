import JSPPenrose.FeasibleMargin
import JSPPenrose.FeasibleTail

/-! The regularization error in the strict direction is uniformly negligible relative to the forcing at infinity. -/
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

namespace Feasible
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 110000
local notation "E" => SpatialPoint
local notation "𝓕" => Filter.cocompact E
open BoundaryPoint

namespace Potential
variable (A : Potential e d)


open Asymptotics

def ratio (A : Potential e d) (x : X) := A.cost x / A.forcing x

omit [T2Space X] in
lemma ratio_cont : Continuous A.ratio :=
  A.cost_cont.div A.forcing_smooth.continuous (fun x => (A.forcing_pos x).ne')

omit [T2Space X] in
lemma cost_small (hd : e.HasRequiredDecay d) :
    (A.cost ∘ e.chart.symm) =o[𝓕] (A.forcing ∘ e.chart.symm) := by
  obtain ⟨L,_,r,_,hr⟩ := A.drift_decay
  obtain ⟨K,_,s,_,hs⟩ := e.regularizedGradientNorm_decay d A.φ A.regularizer A.reg hd
    (A.decay.mono_order (by norm_num)) A.regularizer_decay
  apply A.toWeight.small_error (K := L*K) (p := 3+A.beta)
    (by linarith [A.delta_lt_beta])
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop r,
    tendsto_norm_cocompact_atTop.eventually_gt_atTop s,
    tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with z hz hz' hp
  have h₁ : ‖A.drift (e.chart.symm z)‖ ≤ L * ‖z‖ ^ (-(1 + A.beta)) := by
    simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero,Function.comp_def] using
      hr 0 (by rfl) z hz
  have h₂ : ‖d.regularizedGradientNorm A.φ A.regularizer (e.chart.symm z)‖ ≤
      K * ‖z‖ ^ (-2 : ℝ) := by
    simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero,Function.comp_def] using
      hs 0 (by rfl) z hz'
  rw [Function.comp_apply,cost,norm_mul]
  refine (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.rpow_add hp]
  ring_nf

lemma ratio_zero [ConnectedSpace X] (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty) :
    Tendsto A.ratio (cocompact X) (𝓝 0) :=
  (e.tendsto_cocompact_iff_coordinates d hd hc A.ratio 0).mpr
    (A.cost_small hd).tendsto_div_nhds_zero

end Potential
end Feasible
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
