import JSPPenrose.TwistProjected

/-! A divergence inequality for the projected gradient, with a bounded drift coefficient. -/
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

namespace Equations
variable (H : Equations R)
include H

lemma div_projected (x : X) :
    d.vectorDivergence (projected R) x =
      mvfderiv (I := 𝓡∂ 3) R.N x (electric R x) - d.vectorDivergence (current R) x := by
  have he := electric_reg R x
  have hs := R.regular x
  rw [projected,d.vectorDivergence_sub
    ((hs.smul_section he).mdifferentiableAt (by simp))
    ((current_reg R x).mdifferentiableAt (by simp)),
    d.vectorDivergence_smul (hs.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp)),
    H.balance,mul_zero,zero_add]

lemma projected_identity (x : X) :
    R.u x * d.vectorDivergence (projected R) x =
      4 * d.metric.inner x (projected R x) (electric R x) + 2 * (aligned R x)^2 -
      square R x - 2 * R.N x * d.metric.inner x (electric R x) (electric R x) := by
  rw [H.div_projected,mul_sub,H.project,d.metric.symm x (R.Y x),projected_pair,
    square,current,flux_value,aligned]
  ring

theorem upper (hu : 0 < R.u x) :
    R.u x * d.vectorDivergence (projected R) x ≤
      4 * d.metric.inner x (projected R x) (electric R x) + gradientSq d R.N x / 2 := by
  rw [H.projected_identity]
  have hh := mul_nonneg (H.active x).2.1 (inner_nonneg d x (electric R x))
  linarith only [hh,H.axial_estimate hu,H.square_nonneg x]

omit H in
lemma projection_cut (x : X) :
    mvfderiv (I := 𝓡∂ 3) R.N x (current R x) =
      R.N x * mvfderiv (I := 𝓡∂ 3) R.N x (electric R x) - dissipation R x := by
  have he : projected R x = R.N x • electric R x - current R x := rfl
  rw [dissipation,he,map_sub,map_smul,smul_eq_mul,sub_sub_cancel]

lemma current_bound (hu : 0 < R.u x) (hn : 0 < R.N x) :
    R.u x * |mvfderiv (I := 𝓡∂ 3) R.N x (current R x)| / R.N x ^ 2 ≤
      2 * (R.u x * dissipation R x / R.N x ^ 2) +
        d.metric.inner x (electric R x) (electric R x) + gradientSq d R.N x / (2 * R.N x) := by
  have hplus := inner_nonneg d x (projected R x + R.N x • electric R x)
  have hminus := inner_nonneg d x (projected R x - R.N x • electric R x)
  simp only [map_add,add_apply,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,
    d.metric.symm x (electric R x) (projected R x)] at hplus hminus
  have he := H.project (electric R x)
  rw [d.metric.symm x (R.Y x)] at he
  change _ = _ + 2 * aligned R x * aligned R x at he
  have hh := H.project_le x
  have hs := mul_le_mul_of_nonneg_left (H.axial_estimate hu) hn.le
  have hg : 0 ≤ R.u x * dissipation R x := mul_nonneg hu.le (H.sign hu)
  have h0 := mul_nonneg hn.le (sq_nonneg (aligned R x))
  rw [← (abs_of_pos hu),← abs_mul,abs_of_pos hu]
  rw [projection_cut,mul_sub,mul_left_comm (R.u x),he,div_le_iff₀ (by positivity)]
  rw [abs_le]
  constructor <;> field_simp <;> linarith

end Equations
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
