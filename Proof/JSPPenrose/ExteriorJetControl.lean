import JSPPenrose.ExteriorRayEquations
import JSPPenrose.ExteriorNormalization
import JSPPenrose.ExteriorInteriorSlope

/-! Bounds at the natural quadratic scale of the second-order terms in both equations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

def jetSize (f z : SpatialPoint → ℝ) (x : SpatialPoint) := ‖hess f x‖ + ‖grad z x‖

structure JetBound (A : TensorField) (f z : SpatialPoint → ℝ) (x : SpatialPoint) (K b : ℝ) : Prop where
  z_C2 : ContDiffAt ℝ 2 z x
  f_C3 : ContDiffAt ℝ 3 f x
  regular : DifferentiableAt ℝ A x
  close : ‖A x-1‖ ≤ 1/1000
  change_A : ∀ v, ‖fderiv ℝ A x (spatialDirection v)‖ ≤ K * (b + jetSize f z x)
  z_eq : |L A z x| ≤ K * (b + jetSize f z x)^2
  f_eq : ∀ v, |L A (partialD v f) x| ≤ K * (b + jetSize f z x)^2

theorem eventually_quadratic {a f K : ℕ → ℝ}
    (h : Converges (fun i => ((a i)⁻¹)^2 * f i)) (ha : ∀ i, 0 < a i)
    (hk : Tendsto K atTop atTop) :
    ∀ᶠ i in atTop, |f i| ≤ K i * (a i)^2 := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨c,hc⟩ := exists_gt |l|
  filter_upwards [hl.abs.eventually (gt_mem_nhds hc), hk.eventually_ge_atTop c] with i hi hb
  have hi' := lt_of_lt_of_le (show |(a i)⁻¹ ^ 2 * f i| < c from hi) hb
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),inv_pow,← div_eq_inv_mul] at hi'
  exact (div_le_iff₀ (sq_pos_of_pos (ha i))).mp hi'.le

theorem eventually_linear {a K : ℕ → ℝ} {u : ℕ → CovariantTensor} {v : CovariantTensor}
    (h : Tendsto (fun i => (a i)⁻¹ • u i) atTop (𝓝 v)) (ha : ∀ i, 0 < a i)
    (hk : Tendsto K atTop atTop) :
    ∀ᶠ i in atTop, ‖u i‖ ≤ K i * a i := by
  obtain ⟨c,hc⟩ := exists_gt ‖v‖
  filter_upwards [h.norm.eventually (gt_mem_nhds hc), hk.eventually_ge_atTop c] with i hi hb
  have hi' := lt_of_lt_of_le (show ‖(a i)⁻¹ • u i‖ < c from hi) hb
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (ha i).le),← div_eq_inv_mul] at hi'
  exact (div_le_iff₀ (ha i)).mp hi'.le

theorem Ray.jet_bounds {D : Parameters} (R : Ray D) {b K : ℕ → ℝ}
    (hk : Tendsto K atTop atTop) (hb : ∀ i, 0 < b i)
    (he : ∀ i, R.a i = scaleJet (b i) (hess (R.u i).f (R.x i)) (grad (R.u i).z (R.x i))) :
    ∀ᶠ i in atTop, JetBound (D.A (R.u i)) (R.u i).f (R.u i).z (R.x i) (K i) (b i) := by
  have ha (i) : 0 < R.a i := by rw [he]; exact scale_pos (hb i) _ _
  have hz := eventually_quadratic (f:=fun i => L (D.A (R.u i)) (R.u i).z (R.x i)) R.Lsecond ha hk
  have hf := eventually_all.mpr (fun v =>
    eventually_quadratic (f:=fun i => L (D.A (R.u i)) (partialD v (R.u i).f) (R.x i))
      (R.Lfirst v) ha hk)
  have hd := eventually_all.mpr (fun v =>
    eventually_linear (u:=fun i => fderiv ℝ (D.A (R.u i)) (R.x i) (spatialDirection v))
      (R.chain_limit (coefficients_smooth D.n D.hn R.t).1 v) ha hk)
  have hclose := R.coefficient.eventually (Metric.ball_mem_nhds (1:CovariantTensor)
    (show 0 < (1:ℝ)/1000 by norm_num))
  filter_upwards [R.solves,R.regular,hclose,hz,hf,hd] with i hs hr hc hx h₁ h₂
  have eq : R.a i = b i + jetSize (R.u i).f (R.u i).z (R.x i) := by
    rw [he,scaleJet,jetSize,add_assoc]
  rw [eq] at hx h₁ h₂
  exact ⟨hs.second,hs.first,hr.1.differentiableAt one_ne_zero,(mem_ball_iff_norm.mp hc).le,h₂,hx,h₁⟩

end JSPPenrose.FixedProfileJet.Exterior
