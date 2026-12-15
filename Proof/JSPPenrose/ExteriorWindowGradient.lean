import JSPPenrose.ExteriorTailCutoff

/-! Control of the derivative by the inverse radius on the full support of the cutoff. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open MeasureTheory DeGiorgi

theorem scaled_disk_bound :
    ∃ K ≥ (0:ℝ), ∀ R : ℝ, 0 < R → ∀ x : SpatialPoint, ‖x‖ * ‖fderiv ℝ (disk R) x‖ ≤ K := by
  obtain ⟨K,hK,h⟩ := exists_ballCutoff_gradient_bound
  refine ⟨2*K,by positivity,?_⟩
  intro R hR x
  by_cases hx : ‖x‖ ≤ 2*R
  · have hf := h 0 hR.le (show R < 2*R by linarith) x
    change ‖_root_.gradient (disk R) x‖ ≤ _ at hf
    have eq : ‖_root_.gradient (disk R) x‖ = ‖fderiv ℝ (disk R) x‖ :=
      (InnerProductSpace.toDual ℝ SpatialPoint).symm.norm_map _
    rw [eq,show 2*R-R=R by ring] at hf
    refine (mul_le_mul hx hf (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  · have ev : disk R =ᶠ[𝓝 x] (fun _ => 0) :=
      (continuous_norm.continuousAt.eventually_const_lt (not_le.mp hx)).mono
        fun _ hy => disk_outer hR hy.le
    rw [ev.fderiv_eq]
    simpa only [fderiv_const_apply,norm_zero,mul_zero] using (show 0 ≤ 2*K by positivity)

theorem scaled_window_bound :
    ∃ K ≥ (0:ℝ), ∀ a R : ℝ, 0 < a → a ≤ R → ∀ x : SpatialPoint,
      ‖x‖ * ‖fderiv ℝ (window a R) x‖ ≤ K := by
  obtain ⟨K,hK,h⟩ := scaled_disk_bound
  refine ⟨K+K,add_nonneg hK hK,?_⟩
  intro a R ha hr x
  unfold window
  rw [fderiv_fun_sub ((disk_smooth R).differentiable one_ne_zero x)
    ((disk_smooth a).differentiable one_ne_zero x)]
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg x)).trans
    ((mul_add _ _ _).le.trans (add_le_add (h R (ha.trans_le hr) x) (h a ha x)))

end JSPPenrose.FixedProfileJet.Exterior
