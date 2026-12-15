import JSPPenrose.TwistCutoff

/-! Green integrand for the reciprocal test with inner and outer cutoffs. -/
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

def weight (R : Potentials d) (η : X → ℝ) (a : ℝ) :=
  η * (inverseRise a ∘ R.N)

def positivePart (R : Potentials d) (η : X → ℝ) (a : ℝ) (x : X) :=
  η x * rise a (R.N x) * numerator R x / R.N x ^ 2

def error (R : Potentials d) (η : X → ℝ) (a : ℝ) (x : X) :=
  η x * (R.N x * deriv (rise a) (R.N x)) *
    (mvfderiv (I := 𝓡∂ 3) R.N x (current R x) / R.N x ^ 2)

def outer (R : Potentials d) (η : X → ℝ) (x : X) :=
  mvfderiv (I := 𝓡∂ 3) η x (current R x) / R.N x

lemma weight_reg (R : Potentials d) (h : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ η) (ha : 0 < a) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (weight R η a) :=
  h.mul ((inverse_smooth ha).contMDiff.comp R.regular)

lemma comp_rule (R : Potentials d) {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) (f ∘ R.N) x v =
      deriv f (R.N x) * mvfderiv (I := 𝓡∂ 3) R.N x v := by
  have hf := h.differentiable (by simp) (R.N x)
  have he := mvfderiv_comp_apply x hf.mdifferentiableAt
    ((R.regular x).mdifferentiableAt (by simp)) v
  rw [mvfderiv_eq_fderiv] at he
  rw [he]
  change fderiv ℝ f (R.N x) (mvfderiv (I := 𝓡∂ 3) R.N x v) = _
  rw [fderiv_eq_smul_deriv,smul_eq_mul,mul_comm]

lemma split (R : Potentials d) (h : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ η) (ha : 0 < a)
    (ht : ∀ x, R.N x ≤ 2*a → mvfderiv (I := 𝓡∂ 3) η x = 0) (x : X) :
    d.vectorGreenIntegrand (current R) (weight R η a) x =
      positivePart R η a x + error R η a x + outer R η x := by
  have hr := ((inverse_smooth ha).contMDiff.comp R.regular x).mdifferentiableAt (by simp)
  have ho : inverseRise a (R.N x) * mvfderiv (I := 𝓡∂ 3) η x (current R x) = outer R η x := by
    by_cases hx : R.N x ≤ 2*a
    · simp [outer,ht _ hx]
    rw [inverseRise,(rise_one ha (lt_of_not_ge hx)).self_of_nhds,outer]
    ring
  rw [vectorGreenIntegrand,weight,mvfderiv_mul ((h x).mdifferentiableAt (by simp)) hr,
    Pi.mul_apply,Function.comp_apply,add_apply,smul_apply,smul_apply,smul_eq_mul,
    smul_eq_mul,comp_rule R (inverse_smooth ha),ho]
  by_cases hn : R.N x = 0
  · have he := inverse_zero ha (lt_of_eq_of_lt hn ha)
    rw [he.deriv_eq,deriv_const',he.self_of_nhds]
    simp [positivePart,error,hn]
  rw [deriv_inverse a hn,inverseRise,positivePart,numerator,error]
  field_simp
  ring

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
