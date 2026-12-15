import JSPPenrose.OrbitLapse

/-! Divergence exchange with a smooth positive density. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Orbit
open Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

local notation "δ" => mvfderiv (I := 𝓡∂ 3)


def rate (u : X → ℝ) (x : X) := (u x)⁻¹ • δ u x
def weighted (d : SmoothInitialData X) (u : X → ℝ) (W : SpatialVectorField X) (x : X) :=
  d.vectorDivergence W x + rate u x (W x)

variable {u : X → ℝ} (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) (hp : ∀ x, 0 < u x)

include hp
omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma rate_eq (v : SpatialTangent x) : δ u x v = u x * rate u x v := by
  rw [rate,smul_apply,smul_eq_mul,mul_inv_cancel_left₀ (hp x).ne']

include hu
lemma rate_reg (hw : FieldAt W x) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun y => rate u y (W y)) x :=
  ((hu x).inv₀ (hp x).ne').mul ((hu x).mvfderiv hw (by simp))

lemma rate_derivative (d : SmoothInitialData X) (hw : FieldAt W x) (v : SpatialTangent x) :
    δ (fun y => rate u y (W y)) x v =
      d.hessianTensor u x v (W x) / u x + rate u x (d.connection W x v) -
      rate u x v * rate u x (W x) := by
  have he : (fun y => δ u y (W y)) = u * (fun y => rate u y (W y)) := funext fun y => rate_eq hp _
  have h := d.hessianTensor_apply_of_field (hu x) (hw.mdifferentiableAt (by simp)) v
  rw [he,mvfderiv_mul ((hu x).mdifferentiableAt (by simp))
    ((rate_reg hu hp hw).mdifferentiableAt (by simp))] at h
  simp only [add_apply,smul_apply,smul_eq_mul,rate_eq hp] at h
  apply mul_right_cancel₀ (hp x).ne'
  rw [sub_mul,add_mul,div_mul_cancel₀ _ (hp x).ne']
  linarith only [h]

omit hp in
lemma hessian_flip (d : SmoothInitialData X) (hx : x ∈ (𝓡∂ 3).interior X)
    (v w : SpatialTangent x) : d.hessianTensor u x v w = d.hessianTensor u x w v := by
  rw [d.hessianTensor_apply,d.hessianTensor_apply,hess_symm d hx hu]

theorem weighted_exchange [T2Space X] (d : SmoothInitialData X) (hx : x ∈ (𝓡∂ 3).interior X)
    (hv : FieldAt V x) (hw : FieldAt W x) :
    δ (weighted d u W) x (V x) =
      weighted d u (d.covariantDerivative V W) x -
      tr ((d.connection W x).comp (d.connection V x)) - d.ricciValue x (W x) (V x) +
      d.hessianTensor u x (W x) (V x) / u x - rate u x (V x) * rate u x (W x) := by
  change δ (d.vectorDivergence W + (fun y => rate u y (W y))) x (V x) = _
  rw [mvfderiv_add ((d.vectorDivergence_smoothAt hw).mdifferentiableAt (by simp))
    ((rate_reg hu hp hw).mdifferentiableAt (by simp)),add_apply,divergence_exchange d hv hw,
    rate_derivative hu hp d hw,hessian_flip hu d hx]
  unfold weighted tr covariantDerivative
  ring

end Robinson.Orbit
end JSPPenrose.FixedProfileJet.ExhaustionData
