import JSPPenrose.FeasibleWeight

/-! Every constraint error with decay exponent strictly beyond the forcing has vanishing normalized size. -/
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


namespace Weight
variable (A : Weight e d)
open Asymptotics

omit [T2Space X] in
theorem lower :
    ∀ᶠ z in 𝓕, 2 ^ (-((3 + A.delta) / 2)) * ‖z‖ ^ (-(3 + A.delta)) ≤
      A.forcing (e.chart.symm z) := by
  obtain ⟨r,h⟩ := A.radial
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop r,
    tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with z hz hz'
  rw [h z hz]
  exact euclideanDecayWeight_lower_bound _ (by linarith [A.delta_pos]) _ hz'

omit [T2Space X] in
lemma small_error {G : Type*} [NormedAddCommGroup G] {u : E → G} {p K : ℝ}
    (hp : 3 + A.delta < p)
    (hk : ∀ᶠ z in 𝓕, ‖u z‖ ≤ K * ‖z‖ ^ (-p)) :
    u =o[𝓕] (A.forcing ∘ e.chart.symm) := by
  let k := (2:ℝ) ^ (-((3 + A.delta) / 2))
  have hk₀ : 0 < k := by unfold k; positivity
  have ht : Tendsto (fun z : E => K * ‖z‖ ^ (-(p-(3+A.delta)))) 𝓕 (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using ((tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp
      (show Tendsto (fun z : E => ‖z‖) 𝓕 atTop from tendsto_norm_cocompact_atTop)).const_mul K
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [hk,A.lower,ht.eventually_lt_const (mul_pos hc hk₀),
    tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with z hz hl hb hp'
  rw [Function.comp_apply,Real.norm_of_nonneg (A.forcing_pos _).le]
  apply hz.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hc.le)
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb.le (Real.rpow_nonneg (norm_nonneg z) _))
  rw [mul_assoc,← Real.rpow_add hp']
  exact le_of_eq (by ring_nf)

end Weight
end Feasible
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
