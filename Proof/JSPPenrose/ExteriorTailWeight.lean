import JSPPenrose.ExteriorRadialHessian
import JSPPenrose.DecayIntegrability

/-! Globally integrable majorants for the two exterior power errors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open MeasureTheory

def tail (q : ℝ) : SpatialPoint → ℝ := {y : SpatialPoint | 1 < ‖y‖}.indicator (radial q)

theorem tail_integrable {q : ℝ} (h : 3 < q) : Integrable (tail q) := by
  let V := {y : SpatialPoint | 1 < ‖y‖}
  have ho : IsOpen V := isOpen_lt continuous_const continuous_norm
  apply (integrable_indicator_iff ho.measurableSet).mpr
  apply integrableOn_of_power_decay le_rfl h zero_le_one
  · have hc : ContinuousOn (radial q) V :=
      fun x hx => (radial_smooth q (zero_lt_one.trans hx)).continuousAt.continuousWithinAt
    exact hc.aestronglyMeasurable ho.measurableSet
  · intro x hx
    rw [Real.norm_of_nonneg (radial_pos q (zero_lt_one.trans hx)).le,one_mul]
    exact le_rfl

theorem tail_nonneg (q : ℝ) (x : SpatialPoint) : 0 ≤ tail q x :=
  indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _

def expense (k K d : ℝ) (x : SpatialPoint) :=
  k * tail (2*d) x + 9*k^2*K^2 * tail 4 x

theorem expense_nonneg {k : ℝ} (hk : 0 < k) (K d : ℝ) (x : SpatialPoint) :
    0 ≤ expense k K d x :=
  add_nonneg (mul_nonneg hk.le (tail_nonneg _ _)) (mul_nonneg (by positivity) (tail_nonneg _ _))

theorem expense_integrable (k K : ℝ) {d : ℝ} (hd : 3 < 2*d) :
    Integrable (expense k K d) :=
  ((tail_integrable hd).const_mul _).add
    ((tail_integrable (by norm_num : (3:ℝ)<4)).const_mul _)

theorem expense_eq (k K d : ℝ) {x : SpatialPoint} (hx : 1 < ‖x‖) :
    expense k K d x = k * (radial d x)^2 + 9*k^2*K^2 * (‖x‖^4)⁻¹ := by
  have hm : x ∈ {y : SpatialPoint | 1 < ‖y‖} := hx
  rw [radial_sq,expense,tail,tail,indicator_of_mem hm,indicator_of_mem hm]
  have ha : radial 4 x = (‖x‖^4)⁻¹ := by
    rw [radial,Real.rpow_neg (norm_nonneg _),show (4:ℝ) = ↑(4:ℕ) by norm_num,
      Real.rpow_natCast]
  rw [ha]

end JSPPenrose.FixedProfileJet.Exterior
