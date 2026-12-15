import JSPPenrose.BrayNullNormalize
import JSPPenrose.KIDSeamSymmetric

/-! First derivatives after electric vanishing, and the Codazzi contraction
in the shift direction by symmetry of the lapse Hessian. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal
open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

theorem null_derivatives (hV : ∀ x, Vanishes R x)
    (hu : ∀ x, 0 < R.u x) (he : ∀ x, electric R x = 0) :
    (∀ x, d.gradient R.u x = -(shape d x (R.Y x))) ∧
    (∀ x v, d.connection R.Y x v = -(R.u x • shape d x v)) := by
  refine ⟨fun x => eq_neg_of_add_eq_zero_left (he x),?_⟩
  intro x v
  have hh := hV x v
  rw [q,he,map_zero,zero_apply,zero_smul,smul_zero,sub_zero,zero_sub,neg_eq_zero] at hh
  have hz : rotation R x v = 0 := smul_right_injective (SpatialTangent x) (hu x).ne'
    (hh.trans (smul_zero _).symm)
  exact eq_neg_of_add_eq_zero_left hz

namespace NullKilling
variable (hdU : ∀ x, d.gradient R.u x = -(shape d x (R.Y x)))
  (hdY : ∀ x v, d.connection R.Y x v = -(R.u x • shape d x v))

include hdU hdY

lemma lapse_hessian (a b : SpatialTangent x) :
    d.hessianTensor R.u x a b + d.secondFundamentalDerivative x a (R.Y x) b -
      R.u x * d.metric.inner x (shape d x a) (shape d x b) = 0 := by
  have he : electric R = 0 := by
    funext y
    rw [electric,Pi.add_apply,hdU,raised,neg_add_cancel,Pi.zero_apply]
  have h := electric_deriv R a b
  rw [he,d.connection.isCovariantDerivativeOnUniv.zero,zero_apply,map_zero,zero_apply,
    hdY,map_neg (d.secondFundamentalForm x),neg_apply,map_smul (d.secondFundamentalForm x),
    smul_apply,smul_eq_mul,d.tensor_symmetric x _ b,← shape_pair,d.metric.symm] at h
  linarith only [h]

lemma shift_codazzi [T2Space X] (a b : SpatialTangent x) :
    d.secondFundamentalDerivative x a b (R.Y x) =
      d.secondFundamentalDerivative x b a (R.Y x) := by
  have h := lapse_hessian hdU hdY b a
  rw [KIDSeam.symmetric d R.lapse x b a,d.metric.symm x (shape d x b)] at h
  rw [d.secondFundamentalDerivative_symmetric x a,d.secondFundamentalDerivative_symmetric x b]
  linarith only [h,lapse_hessian hdU hdY a b]

end NullKilling

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

