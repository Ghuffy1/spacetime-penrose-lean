import JSPPenrose.TwistCompactGreen

/-! The regularized logarithmic test of the projected equation. -/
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

def test (R : Potentials d) (η : X → ℝ) (a : ℝ) (x : X) :=
  R.u x * η x ^ 2 / (R.N x + a)

def multiplier (R : Potentials d) (η : X → ℝ) : SpatialVectorField X :=
  (fun y => 4 * η y) • electric R + η • d.gradient R.u +
    (fun y => 2 * R.u y) • d.gradient η

def cost (R : Potentials d) (η : X → ℝ) (a : ℝ) (x : X) :=
  η x ^ 2 * R.u x * dissipation R x / (R.N x + a)^2

lemma mult_reg (R : Potentials d) (h : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ η) :
    Regular (multiplier R η) := by
  intro x
  exact ((((contMDiffAt_const.mul (h x)).smul_section (electric_reg R x)).add_section
    ((h x).smul_section (d.gradient_smooth (R.lapse x)))).add_section
      ((contMDiffAt_const.mul (R.lapse x)).smul_section (d.gradient_smooth (h x))))

lemma mult_pair (R : Potentials d) (η : X → ℝ) (v : SpatialTangent x) :
    d.metric.inner x (multiplier R η x) v =
      4 * η x * d.metric.inner x (electric R x) v +
      η x * mvfderiv (I := 𝓡∂ 3) R.u x v + 2 * R.u x * mvfderiv (I := 𝓡∂ 3) η x v := by
  change d.metric.inner x ((4 * η x) • electric R x + η x • d.gradient R.u x +
    (2 * R.u x) • d.gradient η x) v = _
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,d.gradient_pairing]

namespace Equations
variable (H : Equations R)
include H

lemma test_reg (h : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ η) (ha : 0 < a) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (test R η a) :=
  (R.lapse.mul (h.pow 2)).div₀ (R.regular.add contMDiff_const)
    (fun y => (add_pos_of_nonneg_of_pos (H.active y).2.1 ha).ne')

lemma test_derivative (h : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ η) (ha : 0 < a)
    (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) (test R η a) x v =
      (mvfderiv (I := 𝓡∂ 3) R.u x v * η x ^ 2 +
        2 * R.u x * η x * mvfderiv (I := 𝓡∂ 3) η x v) / (R.N x + a) -
        R.u x * η x ^ 2 * mvfderiv (I := 𝓡∂ 3) R.N x v / (R.N x + a)^2 := by
  have hf : (R.N + fun _ => a) * test R η a = R.u * (η * η) := by
    funext y
    have hn := add_pos_of_nonneg_of_pos (H.active y).2.1 ha
    simp only [Pi.mul_apply,Pi.add_apply,test]
    field_simp
  have hd := (H.test_reg h ha x).mdifferentiableAt (by simp)
  have hs := (R.regular x).mdifferentiableAt (by simp)
  have hu := (R.lapse x).mdifferentiableAt (by simp)
  have he := (h x).mdifferentiableAt (by simp)
  have ht := congrArg (fun f => mvfderiv (I := 𝓡∂ 3) f x v) hf
  rw [mvfderiv_mul (hs.add mdifferentiableAt_const) hd,
    mvfderiv_add hs mdifferentiableAt_const,mvfderiv_const,
    mvfderiv_mul hu (he.mul he),mvfderiv_mul he he] at ht
  simp only [add_apply,smul_apply,smul_eq_mul,Pi.add_apply,Pi.mul_apply,add_zero] at ht
  have hn := add_pos_of_nonneg_of_pos (H.active x).2.1 ha
  rw [show test R η a x = R.u x * η x ^ 2 / (R.N x + a) from rfl] at ht
  field_simp at ht ⊢
  linarith only [ht]

end Equations
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
