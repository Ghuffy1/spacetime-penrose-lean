import JSPPenrose.TwistEnergy

/-! A smooth multiple of the projected norm gradient and its quadratic estimates. -/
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

/-- Half the spatial lapse times the projection of the Killing-norm gradient. -/
def projected (R : Potentials d) : SpatialVectorField X :=
  R.N • electric R - current R

def dissipation (R : Potentials d) (x : X) :=
  mvfderiv (I := 𝓡∂ 3) R.N x (projected R x)

def aligned (R : Potentials d) (x : X) := d.metric.inner x (electric R x) (R.Y x)

def gradientSq (d : SmoothInitialData X) (f : X → ℝ) (x : X) :=
  d.metric.inner x (d.gradient f x) (d.gradient f x)

lemma projected_reg (R : Potentials d) : Regular (projected R) := fun x =>
  (((R.regular x).smul_section (electric_reg R x)).sub_section (current_reg R x))

lemma projected_pair (R : Potentials d) (v : SpatialTangent x) :
    d.metric.inner x (projected R x) v = R.N x * d.metric.inner x (electric R x) v -
      d.metric.inner x (current R x) v := by
  change d.metric.inner x (R.N x • electric R x - current R x) v = _
  rw [map_sub (d.metric.inner x),sub_apply,
    map_smul (d.metric.inner x),smul_apply,smul_eq_mul]

namespace Equations
variable (H : Equations R)
include H

lemma project (v : SpatialTangent x) :
    R.u x * mvfderiv (I := 𝓡∂ 3) R.N x v =
      2 * d.metric.inner x (projected R x) v +
      2 * aligned R x * d.metric.inner x (R.Y x) v := by
  rw [H.moment,projected_pair,aligned]
  ring

lemma project_square (x : X) :
    R.u x * dissipation R x =
      2 * d.metric.inner x (projected R x) (projected R x) +
      2 * (aligned R x)^2 * R.N x := by
  rw [dissipation,H.project,d.metric.symm x (R.Y x),projected_pair R (R.Y x),
    H.orthogonal,aligned]
  ring

lemma project_le (x : X) :
    2 * d.metric.inner x (projected R x) (projected R x) ≤ R.u x * dissipation R x := by
  rw [H.project_square]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (H.active x).2.1)

lemma sign (hu : 0 < R.u x) : 0 ≤ dissipation R x :=
  nonneg_of_mul_nonneg_right ((mul_nonneg (by norm_num) (inner_nonneg d x _)).trans
    (H.project_le x)) hu

lemma orthogonal_split (x : X) :
    R.u x * gradientSq d R.N x =
      2 * dissipation R x + 4 * R.u x * (aligned R x)^2 := by
  rw [gradientSq,d.gradient_pairing,H.project,d.metric.symm x (projected R x),
    d.metric.symm x (R.Y x),d.gradient_pairing,d.gradient_pairing,H.derivative_shift,
    aligned,dissipation]
  ring

lemma axial_estimate (hu : 0 < R.u x) : 4 * (aligned R x)^2 ≤ gradientSq d R.N x := by
  apply le_of_mul_le_mul_left _ hu
  rw [H.orthogonal_split]
  linarith only [H.sign hu]

end Equations
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
