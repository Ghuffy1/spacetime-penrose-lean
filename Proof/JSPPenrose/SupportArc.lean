import Mathlib.Analysis.Calculus.DerivativeTest
import JSPPenrose.ExteriorSecondForm
import JSPPenrose.ExteriorLinearCalculus

/-! First and second derivatives of a test function along a quadratic arc. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {f φ : SpatialPoint → ℝ} {ψ : ℝ → ℝ} {x : SpatialPoint}
  {g A : TensorField} {s τ : ℝ}

def supportArc (x v w : SpatialPoint) (t : ℝ) := x + t • v + t^2 • w

theorem arc_zero (x v w : SpatialPoint) : supportArc x v w 0 = x := by
  simp [supportArc]

theorem arc_smooth (x v w : SpatialPoint) : ContDiff ℝ 2 (supportArc x v w) := by
  unfold supportArc
  fun_prop

theorem arc_derivative (x v w : SpatialPoint) (t : ℝ) :
    HasDerivAt (supportArc x v w) (v + (2*t) • w) t := by
  unfold supportArc
  simpa only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using
    (hasDerivAt_add_smul x v t).fun_add (((hasDerivAt_id' t).pow 2).smul_const w)

theorem arc_chain (hf : ContDiffAt ℝ 2 f x) (v w : SpatialPoint) :
    let u := f ∘ supportArc x v w
    deriv u 0 = fderiv ℝ f x v ∧
      deriv (deriv u) 0 = secondForm f x v v + 2 * fderiv ℝ f x w := by
  let γ := supportArc x v w
  intro u
  have e : γ 0 = x := arc_zero _ _ _
  have d : HasDerivAt γ v 0 := by simpa only [mul_zero,zero_smul,add_zero] using arc_derivative x v w 0
  have he : deriv u =ᶠ[𝓝 0] fun t => fderiv ℝ f (γ t) (v + (2*t) • w) := by
    have hv := (show Tendsto γ (𝓝 0) (𝓝 x) by rw [← e]; exact d.continuousAt.tendsto).eventually
      (nearby_diff hf)
    filter_upwards [hv] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (arc_derivative x v w t)).deriv
  have h₂ : HasFDerivAt (fderiv ℝ f) (secondForm f x) (γ 0) := by
    rw [e]
    exact ((hf.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hv : HasDerivAt (fun t : ℝ => v + (2*t) • w) ((2:ℝ) • w) 0 := by
    simpa only [mul_one] using (((hasDerivAt_id' (0:ℝ)).const_mul 2).smul_const w).const_add v
  constructor
  · rw [he.eq_of_nhds,e,mul_zero,zero_smul,add_zero]
  · rw [he.deriv_eq]
    simpa only [Function.comp_apply,e,mul_zero,zero_smul,add_zero,map_smul,smul_eq_mul] using
      ((h₂.comp_hasDerivAt 0 d).clm_apply hv).deriv

theorem second_deriv_nonpos {u : ℝ → ℝ} (h : IsLocalMax u 0)
    (hu : ContDiffAt ℝ 2 u 0) : deriv (deriv u) 0 ≤ 0 := by
  have he : iteratedDeriv 2 u 0 ≤ 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv,iteratedFDeriv_two_apply]
    exact h.fderiv_fderiv_nonpos hu 1
  simpa only [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_zero] using he

end JSPPenrose.FixedProfileJet.Exterior
