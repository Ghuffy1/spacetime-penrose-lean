import JSPPenrose.AMOuterEuclidean
import JSPPenrose.AMOuterSlopeHessian
import JSPPenrose.AMOuterBaseJet
import JSPPenrose.AMOuterInverseRadius
import JSPPenrose.AMOuterJetStrip

/-! C², position, and viscosity bounds on a fixed inverse graph chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

open Inverse
variable {D : Background} {L : Plane} {F G : Seq} {y : ℕ → SpatialPoint}
    {f g : Field} {x p z : SpatialPoint} {r R a b C : ℝ}
    {ν t : ℕ → ℝ}

theorem branch_bounds (h : Window L f x R C) (hr : Radius R C r)
    (hg : Graph L f x (ball 0 r) g) (h0 : g 0 = 0) (hz : z ∈ ball 0 r) :
    site x L g z ∈ ball x R ∧ |f (site x L g z) - f x| ≤ 1 ∧
    d₁ (grad g z) (grad g z) ≤ 16 ∧ ∀ i j, |hess g z i j| ≤ 64 * C := by
  have ht := branch_height hg h0 hr.pos hz
  have hpr : ‖z‖ ≤ r := by simpa using (mem_ball.mp hz).le
  have hs := (at_of_open hg isOpen_ball hz).slope_bound
  refine ⟨h.inside hr hpr (by linarith : |g z| ≤ 4*r),?_,?_,?_⟩
  · have he := (hg z hz).2.2
    unfold residual at he
    change |f (affineMap x 1 L (z,g z)) - f x| ≤ 1
    have ha := abs_le.mp (actual_time_bound L z (g z))
    exact abs_le.mpr ⟨by linarith [hr.time],by linarith [hr.time]⟩
  · rw [Wsq_eye] at hs; linarith
  · intro i j
    have hc := (hg z hz).1
    have hh := (curvature_coercive hc).trans (mul_le_mul
      (pow_le_pow_left₀ (Wsq_eye_pos _).le hs.le 3) (h.branch_curvature hr hg h0 hz)
      (size_data hc).1 (by positivity))
    have hp := h.constant
    exact le_of_sq_le_sq (by rw [sq_abs]; linarith only [hh,d₂_entry (hess g z) i j])
      (by positivity)

theorem branch_weight (hg : Graph L f x (ball 0 r) g) (hz : z ∈ ball 0 r)
    (ha : 0 ≤ a) (j : ℕ) :
    |a / num L (grad g z)^j| ≤ a * Real.sqrt (Wsq eye (grad f (site x L g z)))^j := by
  have he := at_of_open hg isOpen_ball hz
  have hi := he.inverse
  have hn := he.num_pos
  have hd := he.base.2.1
  let D := Inverse.denom L (grad f (site x L g z))
  have hu : D ≤ Real.sqrt (Wsq eye (grad f (site x L g z))) := by
    rw [Real.le_sqrt (show 0 ≤ D from hd.le) (Wsq_eye_pos _).le]
    exact (le_mul_of_one_le_left (sq_nonneg D)
      (show 1 ≤ Wsq eye (grad g z) by rw [Wsq_eye]; exact le_add_of_nonneg_right (d₁_nonneg _))).trans_eq he.factor
  have hi' : (num L (grad g z))⁻¹ = D := inv_eq_of_mul_eq_one_right hi
  rw [div_eq_mul_inv,← inv_pow,hi',abs_of_nonneg
    (mul_nonneg ha (pow_nonneg (show 0 ≤ D from hd.le) j))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hu _) ha

theorem branch_uniform (h : ∀ n, Window L (F n) (y n) R C) (hr : Radius R C r)
    (hg : ∀ n, Graph L (F n) (y n) (ball 0 r) (G n)) (h0 : ∀ n, G n 0 = 0) :
    Uniform G 2 (ball 0 r) := by
  refine uniform_two (A:=4*r) (B:=4) (C:=64*C) ?_ ?_
    (fun n z hz => (branch_bounds (h n) hr (hg n) (h0 n) hz).2.2.2)
  · intro n z hz
    have ht := branch_height (hg n) (h0 n) hr.pos hz
    have hpr : ‖z‖ ≤ r := by simpa using (mem_ball.mp hz).le
    linarith
  · intro n z hz i
    have hh := (branch_bounds (h n) hr (hg n) (h0 n) hz).2.2.1
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    exact (d₁_entry _ _).trans (by linarith)

end Higher

end JSPPenrose.AMOuter.Curvature
