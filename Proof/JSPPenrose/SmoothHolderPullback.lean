import JSPPenrose.CutChartGradientHolder

/-! Transfer a C¹ Hölder bound through a smooth change of coordinates. The
neighborhood and constants are common to all fields with the stated bounds. -/
noncomputable section
namespace JSPPenrose.ChartComparison
open Filter Metric Set
open scoped NNReal Topology ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private theorem derivative_comp_distance
    (A B : SpatialPoint →L[ℝ] ℝ) (D E : SpatialPoint →L[ℝ] SpatialPoint) :
    dist (A.comp D) (B.comp E) ≤ dist A B * ‖D‖ + ‖B‖ * dist D E := by
  refine (dist_triangle _ (B.comp D) _).trans (add_le_add ?_ ?_)
  · rw [dist_eq_norm,dist_eq_norm,← ContinuousLinearMap.sub_comp]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  · rw [dist_eq_norm,dist_eq_norm,← ContinuousLinearMap.comp_sub]
    exact ContinuousLinearMap.opNorm_comp_le _ _

theorem smooth_pullback_gradient_holder (g : SpatialPoint → SpatialPoint) (x : SpatialPoint)
    (smooth : ContDiffAt ℝ 2 g x) (U : Set SpatialPoint) (hit : U ∈ 𝓝 (g x))
    (V : ℝ) (hV : 0 ≤ V) (C α : ℝ≥0) (one : α ≤ 1) :
    ∃ W ∈ 𝓝 x, MapsTo g W U ∧ ∃ B ≥ (0:ℝ), ∃ L : ℝ≥0,
      ∀ w : SpatialPoint → ℝ, (∀ y ∈ U, DifferentiableAt ℝ w y) →
        (∀ y ∈ U, ‖gradient w y‖ ≤ V) → HolderOnWith C α (gradient w) U →
        (∀ y ∈ W, ‖gradient (w ∘ g) y‖ ≤ B) ∧ HolderOnWith L α (gradient (w ∘ g)) W := by
  have cg := smooth.continuousAt
  have dg := smooth.fderiv_right (m := 1) (by norm_num)
  obtain ⟨K,S,hS,hK⟩ := (smooth.of_le (show (1:ℕ∞ω) ≤ 2 by norm_num)).exists_lipschitzOnWith
  obtain ⟨J,T,hT,hJ⟩ := dg.exists_lipschitzOnWith
  let R := ‖fderiv ℝ g x‖ + 1
  have hR : 0 ≤ R := by unfold R; positivity
  have small : ∀ᶠ y in 𝓝 x, y ∈ S ∧ y ∈ T ∧ y ∈ ball x (1/2) ∧ g y ∈ U ∧
      DifferentiableAt ℝ g y ∧ ‖fderiv ℝ g y‖ ≤ R := by
    filter_upwards [hS,hT,ball_mem_nhds x (by norm_num : (0:ℝ) < 1/2),
      cg.preimage_mem_nhds hit, smooth.eventually (by simp),
      dg.continuousAt.norm.eventually (gt_mem_nhds (show ‖fderiv ℝ g x‖ < R from
        lt_add_one _))] with y hs ht hball hu hy hdy
    exact ⟨hs,ht,hball,hu,hy.differentiableAt (by norm_num),le_of_lt hdy⟩
  let W := {y | y ∈ S ∧ y ∈ T ∧ y ∈ ball x (1/2) ∧ g y ∈ U ∧
      DifferentiableAt ℝ g y ∧ ‖fderiv ℝ g y‖ ≤ R}
  have maps : MapsTo g W U := fun _ hy => hy.2.2.2.1
  let L : ℝ := C * (K : ℝ) ^ (α : ℝ) * R + V * J
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨W,small,maps,V*R,mul_nonneg hV hR,L.toNNReal,?_⟩
  intro w diff bnd hold
  have chain (y : SpatialPoint) (hy : y ∈ W) :
      fderiv ℝ (w ∘ g) y = (fderiv ℝ w (g y)).comp (fderiv ℝ g y) :=
    fderiv_comp y (diff _ (maps hy)) hy.2.2.2.2.1
  have op (y : SpatialPoint) (hy : y ∈ W) : ‖fderiv ℝ w (g y)‖ ≤ V := by
    simpa only [gradient, LinearIsometryEquiv.norm_map] using bnd _ (maps hy)
  constructor
  · intro y hy
    rw [gradient,LinearIsometryEquiv.norm_map,chain y hy]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (op y hy) hy.2.2.2.2.2 (norm_nonneg _) hV)
  apply CompactFlatHessian.holderOnWith_of_real_distance_bound L hL α
  intro y hy z hz
  have near : dist y z ≤ 1 := by
    have ly := mem_ball.mp hy.2.2.1
    have lz := mem_ball.mp hz.2.2.1
    exact (dist_triangle_right y z x).trans (by linarith)
  have lower : dist y z ≤ dist y z ^ (α : ℝ) :=
    Real.self_le_rpow_of_le_one dist_nonneg near (by exact_mod_cast one)
  have H : dist (fderiv ℝ w (g y)) (fderiv ℝ w (g z)) ≤
      (C : ℝ) * (K : ℝ) ^ (α : ℝ) * dist y z ^ (α : ℝ) := by
    have bound := hold.dist_le (maps hy) (maps hz)
    simp only [gradient, (InnerProductSpace.toDual ℝ SpatialPoint).symm.isometry.dist_eq] at bound
    refine bound.trans ?_
    rw [mul_assoc,← Real.mul_rpow K.coe_nonneg dist_nonneg]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (hK.dist_le_mul y hy.1 z hz.1) α.coe_nonneg) C.coe_nonneg
  have H' : dist (fderiv ℝ g y) (fderiv ℝ g z) ≤ (J : ℝ) * dist y z ^ (α : ℝ) :=
    (hJ.dist_le_mul y hy.2.1 z hz.2.1).trans (mul_le_mul_of_nonneg_left lower J.coe_nonneg)
  unfold gradient
  rw [(InnerProductSpace.toDual ℝ SpatialPoint).symm.isometry.dist_eq,chain y hy,chain z hz]
  refine (derivative_comp_distance _ _ _ _).trans ?_
  calc
    _ ≤ (C * (K : ℝ) ^ (α : ℝ) * dist y z ^ (α : ℝ)) * R +
        V * ((J : ℝ) * dist y z ^ (α : ℝ)) :=
      add_le_add (mul_le_mul H hy.2.2.2.2.2 (norm_nonneg _) (by positivity))
        (mul_le_mul (op z hz) H' dist_nonneg hV)
    _ = L * dist y z ^ (α : ℝ) := by unfold L; ring

end JSPPenrose.ChartComparison
