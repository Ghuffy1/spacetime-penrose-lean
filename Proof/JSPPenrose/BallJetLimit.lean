import JSPPenrose.CompactC1JetCompactness
import JSPPenrose.CommonBoundedJet

/-! Local C¹ compactness preserves the exact Hölder constant on a smaller ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

theorem ball_jet_limit {x : SpatialPoint} {R K L α B : ℝ} (hR : 0 < R) (hα : 0 < α)
    (hL : 0 < L) (hB : 0 ≤ B) (w : ℕ → SpatialPoint → ℝ)
    (reg : ∀ n, ContDiffOn ℝ 1 (w n) (ball x R))
    (values : ∀ n, |w n x| ≤ B)
    (osc : ∀ n, ∀ y ∈ ball x R, ∀ z ∈ ball x R,
      ‖fderiv ℝ (w n) z - fderiv ℝ (w n) y‖ ≤ K * dist z y ^ α)
    (der : ∀ n, ∀ y ∈ ball x R, ‖fderiv ℝ (w n) y‖ ≤ L)
    (lip : ∀ n, ∀ y ∈ ball x R, ∀ z ∈ ball x R, |w n z - w n y| ≤ L * dist z y) :
    ∃ u : SpatialPoint → ℝ, ContDiffOn ℝ 1 u (ball x (R/2)) ∧
      (∀ y ∈ ball x (R/2), ∀ z ∈ ball x (R/2), ‖fderiv ℝ u z - fderiv ℝ u y‖ ≤ K * dist z y ^ α) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoUniformlyOn (w ∘ φ) u atTop (ball x (R/2)) := by
  let V := closedBall x (R/2)
  let : CompactSpace V := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have cv : Convex ℝ V := convex_closedBall _ _
  have ne : (interior V).Nonempty :=
    ⟨x,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (half_pos hR))⟩
  have cl : closure (interior V) = V := by
    rw [cv.closure_interior_eq_closure_of_nonempty_interior ne]
    exact isClosed_closedBall.closure_eq
  have uniq := uniqueDiffOn_convex cv ne
  have sub : V ⊆ ball x R := closedBall_subset_ball (half_lt_self hR)
  have hd (n : ℕ) (y : SpatialPoint) (hy : y ∈ V) :
      fderivWithin ℝ (w n) V y = fderiv ℝ (w n) y :=
    ((reg n |>.contDiffAt (isOpen_ball.mem_nhds (sub hy))).differentiableAt one_ne_zero).fderivWithin (uniq y hy)
  have bd (n : ℕ) (y : SpatialPoint) (hy : y ∈ V) :
      |w n y| ≤ B + L*R + L ∧ ‖fderivWithin ℝ (w n) V y‖ ≤ B + L*R + L := by
    rw [hd n y hy]
    refine ⟨?_,by linarith [der n y (sub hy),mul_pos hL hR]⟩
    have h := (lip n x (mem_ball_self hR) y (sub hy)).trans
      (mul_le_mul_of_nonneg_left (mem_ball.mp (sub hy)).le hL.le)
    linarith [values n,abs_sub_abs_le_abs_sub (w n y) (w n x)]
  obtain ⟨u,regu,φ,inc,val,df⟩ := CompactC1Jet.exists_C1_subsequence_of_derivative_holder
    cv cl uniq w (fun n => (reg n).mono sub) (B+L*R+L) K α (by positivity) hα bd (by
      intro n y z hy hz
      rw [hd n y hy,hd n z hz,dist_eq_norm]
      exact osc n z (sub hz) y (sub hy))
  refine ⟨u,regu.mono ball_subset_closedBall,?_,φ,inc,val.mono ball_subset_closedBall⟩
  intro y hy z hz
  have lim (a : SpatialPoint) (ha : a ∈ ball x (R/2)) :
      Tendsto (fun n => fderiv ℝ (w (φ n)) a) atTop (𝓝 (fderiv ℝ u a)) := by
    have h := df.tendsto_at (ball_subset_closedBall ha)
    rw [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds ha) ball_subset_closedBall)] at h
    exact h.congr' (Eventually.of_forall fun n => hd (φ n) a (ball_subset_closedBall ha))
  apply le_of_tendsto ((lim z hz).sub (lim y hy)).norm
  exact Eventually.of_forall fun n => osc (φ n) y (sub (ball_subset_closedBall hy))
    z (sub (ball_subset_closedBall hz))

end JSPPenrose.CompactFlatHessian
