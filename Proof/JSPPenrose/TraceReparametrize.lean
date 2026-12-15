import JSPPenrose.TraceProjection
import JSPPenrose.ExteriorLinearCalculus

/-! First and second derivatives of a scalar composition and their contraction with the same covariant trace. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {f φ : SpatialPoint → ℝ} {ψ : ℝ → ℝ} {x : SpatialPoint}
  {g A : TensorField} {s τ : ℝ}

theorem grad_reparam (hf : DifferentiableAt ℝ f x) (hψ : DifferentiableAt ℝ ψ (f x))
    (i : SpatialIndex) : partialD i (ψ ∘ f) x = deriv ψ (f x) * partialD i f x := by
  unfold partialD
  rw [(hψ.hasDerivAt.comp_hasFDerivAt x hf.hasFDerivAt).fderiv]
  rfl

theorem L_reparam (A : TensorField) (hf : ContDiffAt ℝ 2 f x) (hψ : ContDiff ℝ 2 ψ) :
    L A (ψ ∘ f) x =
      deriv ψ (f x) * L A f x + deriv (deriv ψ) (f x) * covSquare (A x) (grad f x) := by
  have hd := hψ.differentiable (by norm_num)
  have hd' := hψ.differentiable_deriv_two
  have hr := hf.differentiableAt (by norm_num)
  have ev (j : SpatialIndex) : partialD j (ψ ∘ f) =ᶠ[𝓝 x]
      (fun y => (deriv ψ ∘ f) y * partialD j f y) :=
    (nearby_diff hf).mono fun _ h => grad_reparam h (hd _) j
  rw [← covSquare_eq]
  simp only [L,hess,grad,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [grad_congr (ev j),grad_mul ((hd' _).comp _ hr) (partial_diff hf j),grad_reparam hr (hd' _)]
  simp only [Function.comp_apply]
  ring

theorem covL_reparam (A g : TensorField) (hf : ContDiffAt ℝ 2 f x) (hψ : ContDiff ℝ 2 ψ) :
    covL A g (ψ ∘ f) x =
      deriv ψ (f x) * covL A g f x + deriv (deriv ψ) (f x) * covSquare (A x) (grad f x) := by
  have hg : grad (ψ ∘ f) x = deriv ψ (f x) • grad f x :=
    funext (grad_reparam (hf.differentiableAt (by norm_num)) (hψ.differentiable (by norm_num) _))
  rw [covL,covL,L_reparam A hf hψ,hg]
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (connection A g x _),← Finset.mul_sum]
  ring

def signedCap (s τ : ℝ) (f : SpatialPoint → ℝ) (x : SpatialPoint) := s * τ * f x

theorem cap_derivatives (hf : ContDiffAt ℝ 2 f x) (hψ : ContDiff ℝ 2 ψ)
    (s τ : ℝ) (A g : TensorField) :
    let u := signedCap s τ f
    let a := deriv ψ (u x) * τ
    grad (ψ ∘ u) x = (a*s) • grad f x ∧
    covL A g (ψ ∘ u) x = a*s*covL A g f x +
      deriv (deriv ψ) (u x) * ((s*τ)^2 * covSquare (A x) (grad f x)) := by
  intro u a
  have hu : ContDiffAt ℝ 2 u x := contDiffAt_const.mul hf
  have hg : grad u x = (s*τ) • grad f x :=
    funext (grad_const_mul (hf.differentiableAt (by norm_num)) _)
  have hg' : grad (ψ ∘ u) x = deriv ψ (u x) • grad u x :=
    funext (grad_reparam (hu.differentiableAt (by norm_num)) (hψ.differentiable (by norm_num) _))
  have he : deriv ψ (u x)*(s*τ) = a*s := by unfold a; ring
  rw [hg',hg,smul_smul,he,covL_reparam _ _ hu hψ,hg,covSquare_scale]
  unfold u signedCap
  rw [covL_scale _ _ hf]
  constructor
  · rfl
  · unfold a u signedCap
    ring

end JSPPenrose.FixedProfileJet.Exterior
