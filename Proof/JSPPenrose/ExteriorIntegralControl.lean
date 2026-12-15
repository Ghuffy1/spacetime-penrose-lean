import JSPPenrose.ExteriorYoung
import JSPPenrose.ExteriorTailWeight

/-! The squared cutoff times the absolute cost is dominated by a function with a fixed integral. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open MeasureTheory DeGiorgi

open Bornology

variable {f : SpatialPoint → ℝ} {V : SpatialPoint → CartesianPoint} {a k d R K : ℝ}

structure ExteriorBound (f : SpatialPoint → ℝ) (V : SpatialPoint → CartesianPoint) (a k d : ℝ) : Prop where
  large : 1 < a
  pos : 0 < k
  power : 3 < 2*d
  regular : ∀ x, a ≤ ‖x‖ → ContDiffAt ℝ 1 V x
  estimate : ∀ x, a ≤ ‖x‖ → k⁻¹ * (|f x| + (‖x‖ * ‖V x‖)^2) ≤
    spatialDivergence V x + (radial d x)^2

def control (a R k K d : ℝ) (V : SpatialPoint → CartesianPoint) (y : SpatialPoint) :=
  k * action (window a R) V y + expense k K d y

theorem ExteriorBound.pointwise (h : ExteriorBound f V a k d) (hr : a ≤ R)
    (hK : ∀ x : SpatialPoint, ‖x‖ * ‖fderiv ℝ (window a R) x‖ ≤ K) (x : SpatialPoint) :
    (window a R x)^2 * |f x| ≤ control a R k K d V x := by
  unfold control
  have ha := zero_lt_one.trans h.large
  by_cases hx : x ∈ tsupport (window a R)
  · have hi := (window_support ha hr hx).1
    rw [expense_eq _ _ _ (h.large.trans_le hi)]
    exact window_algebra h.pos (ha.trans_le hi) (norm_nonneg _) (sq_nonneg _) (window_bounded _ _ _)
      (hK x) (h.estimate x hi)
      (cross_bound ((window_smooth a R).differentiable one_ne_zero x) V)
  · rw [image_eq_zero_of_notMem_tsupport hx,action_zero hx,zero_pow (by decide : 2 ≠ 0),
      zero_mul,mul_zero,zero_add]
    exact expense_nonneg h.pos _ _ _

theorem ExteriorBound.control_integrable (h : ExteriorBound f V a k d) (hr : a ≤ R) (K : ℝ) :
    Integrable (control a R k K d V) ∧
    (∫ y, control a R k K d V y) = ∫ y, expense k K d y := by
  have ha := zero_lt_one.trans h.large
  have he := expense_integrable k K h.power
  obtain ⟨hi,zero⟩ := action_integral (window_smooth a R) (window_compact ha hr)
    (fun y hy => h.regular y (window_support ha hr hy).1)
  refine ⟨(hi.const_mul _).add he,?_⟩
  unfold control
  rw [integral_add (hi.const_mul k) he,integral_const_mul,zero,mul_zero,zero_add]

end JSPPenrose.FixedProfileJet.Exterior
