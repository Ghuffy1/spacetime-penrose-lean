import JSPPenrose.TwistLogTest

/-! Completing the square in the logarithmic test gives a bound independent of the regularizing parameter. -/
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

variable {η : X → ℝ} {a : ℝ}

def budget (R : Potentials d) (η : X → ℝ) (C : ℝ) (x : X) :=
  C * η x ^ 2 + d.metric.inner x (multiplier R η x) (multiplier R η x) / 2

namespace Equations
variable (H : Equations R)
include H

lemma absorb (x : X) (r t : ℝ) (w : SpatialTangent x) :
    4*t*r * d.metric.inner x w (projected R x) ≤ t^2 * d.metric.inner x w w +
      2 * r^2 * R.u x * dissipation R x := by
  have hh := inner_nonneg d x (t • w - (2*r) • projected R x)
  simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,
    d.metric.symm x (projected R x) w] at hh
  have h1 := mul_le_mul_of_nonneg_left (H.project_le x) (sq_nonneg r)
  linarith only [hh,h1]

lemma estimate (h : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ η) (ha : 0 < a) (hu : 0 < R.u x)
    {C : ℝ} (hc : 0 < C) (hg : gradientSq d R.N x ≤ C * R.N x) :
    cost R η a x + 2 * d.vectorGreenIntegrand (projected R) (test R η a) x ≤ budget R η C x := by
  have ht := add_pos_of_nonneg_of_pos (H.active x).2.1 ha
  have he := H.absorb x (η x) (R.N x+a) (multiplier R η x)
  rw [mult_pair,d.metric.symm x (electric R x) (projected R x)] at he
  have h1 := mul_le_mul_of_nonneg_left (H.upper hu)
    (mul_nonneg (sq_nonneg (η x)) ht.le)
  have h2 := mul_le_mul_of_nonneg_left (hg.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ha.le) hc.le))
    (mul_nonneg (sq_nonneg (η x)) ht.le)
  rw [vectorGreenIntegrand,H.test_derivative h ha,cost,budget,test,
    show mvfderiv (I := 𝓡∂ 3) R.N x (projected R x) = dissipation R x from rfl]
  field_simp
  linarith only [he,h1,h2]

end Equations
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
