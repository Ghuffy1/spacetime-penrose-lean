import JSPPenrose.VariationRay

/-! Linear tests on the active unit ball imply pointwise causality of the lapse and shift, including at zero lapse. -/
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

variable {M : Separation.State (Slots d)}
namespace Interior
variable (H : Interior w M R)
include H

lemma quadratic (x : X) (r : ℝ) :
    0 ≤ R.u x * (r^2 + d.metric.inner x (R.Y x) (R.Y x)) -
      2 * r * d.metric.inner x (R.Y x) (R.Y x) := by
  let p := fun x => (- (2*r)) • d.metric.inner x (R.Y x)
  have ha : C∞ (fun x => r^2 + d.metric.inner x (R.Y x) (R.Y x)) :=
    contMDiff_const.add (pair_reg d R.shift R.shift)
  have hp : smoothCovector p := by
    intro V hV
    exact contMDiff_const.mul (pair_reg d R.shift hV)
  have he (z : Ray d) : 0 ≤ r^2 + d.metric.inner z.base (R.Y z.base) (R.Y z.base) + p z.base z.v := by
    have h := d.metric_nonneg z.base (R.Y z.base - r • z.v)
    simp only [map_sub,sub_apply,map_smul,smul_apply,
      smul_eq_mul,d.metric.symm z.base z.v (R.Y z.base)] at h
    unfold p
    rw [smul_apply,smul_eq_mul]
    linarith only [h,mul_le_mul_of_nonneg_left z.unit (sq_nonneg r)]
  have h := H.inequality ha hp he x
  change 0 ≤ R.u x * (r^2 + d.metric.inner x (R.Y x) (R.Y x)) +
    -(2*r) * d.metric.inner x (R.Y x) (R.Y x) at h
  linarith only [h]

lemma causal (x : X) : 0 ≤ R.N x := by
  rw [Potentials.N]
  rcases (H.lapse x).eq_or_lt with h|h
  · have ht := H.quadratic x 1
    rw [← h] at ht ⊢
    linarith only [ht]
  apply nonneg_of_mul_nonneg_right _ h
  linarith only [H.quadratic x (R.u x)]

lemma active (hd : d.SatisfiesDominantEnergyCondition) (x : X) : Saturated R x :=
  ⟨hd x,H.causal x,H.saturated x⟩

end Interior
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
