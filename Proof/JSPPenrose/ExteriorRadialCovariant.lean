import JSPPenrose.ExteriorRadialAxial
import JSPPenrose.ExteriorCovariant

/-! The inverse-radius powers are supersolutions for every profile when the field gradient is radial. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {D : Parameters} {U : Fields} {q : ℝ}

theorem radial_covL (A g : TensorField) (d : ℝ) {x : SpatialPoint} (hx : 0 < ‖x‖) :
    covL A g (radial d) x =
      d * radial (d+2) x * radialForm d (A x) (direction x) (scaledΓ g x) := by
  rw [covL,radial_contraction A d hx,radialForm,mul_add,sub_eq_add_neg]
  refine congrArg₂ (·+·) rfl ?_
  simp only [connection,grad,grad_radial d hx,scaledΓ,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_neg_distrib,direction_component]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  field_simp

theorem grad_radial_axis (d : ℝ) {x : SpatialPoint} (hx : 0 < ‖x‖) :
    grad (radial d) x = (-d * radial (d+2) x * ‖x‖) • (direction x).ofLp := by
  funext i
  change partialD _ _ _ = _ * direction x i
  rw [grad_radial _ hx,direction_component]
  field_simp

theorem axis_principal (g : CovariantTensor) (n : ℝ) (hn : 0 < n) (j : Input)
    (v : SpatialPoint) {a : ℝ} (ha : j.2.2.1 = a • v.ofLp) :
    ∃ c ≥ (0:ℝ), tracePrincipal g n hn j = g - c • axis g v := by
  have hc : 0 ≤ correction g n hn j := mul_nonneg
    (div_nonneg (add_nonneg (profileSlope_bounds hn.le _).1 (by norm_num))
      (response_pos g n hn j).le) (sq_nonneg _)
  refine ⟨correction g n hn j * a^2,mul_nonneg hc (sq_nonneg _),?_⟩
  ext i k
  simp only [tracePrincipal,gradient,ha,Matrix.mulVec_smul,Matrix.sub_apply,Matrix.smul_apply,
    vecMulVec_apply,Pi.smul_apply,smul_eq_mul,axis]
  ring

def radialCondition (d : ℝ) (g : TensorField) (x : SpatialPoint) : Prop :=
  radialForm d (g x)⁻¹ (direction x) (scaledΓ g x) < 0 ∧
  0 < radialForm d (axis (g x)⁻¹ (direction x)) (direction x) (scaledΓ g x)

theorem radial_negative {d : ℝ} (hd : 0 < d) {x : SpatialPoint} (hx : 0 < ‖x‖)
    (h : radialCondition d U.g x) (D : Parameters)
    {a : ℝ} (ha : grad U.f x = a • (direction x).ofLp) :
    covL (D.A U) U.g (radial d) x < 0 := by
  obtain ⟨c,hc,eq⟩ := axis_principal (U.g x)⁻¹ D.n D.hn (reduced (U.state x))
    (direction x) (a:=a) ha
  change D.A U x = _ at eq
  rw [radial_covL _ _ _ hx,eq,radialForm_lin]
  exact mul_neg_of_pos_of_neg (mul_pos hd (radial_pos _ hx))
    (lt_of_le_of_lt (sub_le_self _ (mul_nonneg hc h.2.le)) h.1)

end JSPPenrose.FixedProfileJet.Exterior
