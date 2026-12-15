import JSPPenrose.ExteriorSmallChain

/-! Scalar product, summation and bounded factors in radial little-o estimates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {p q : ℝ} {f g : SpatialPoint → ℝ}

theorem EndSmall.mul (h : EndSmall p f) (k : EndSmall q g) :
    EndSmall (p+q) (fun x => f x * g x) := by
  unfold EndSmall at *
  have ht := h.mul k
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx
  simp only [smul_eq_mul,Real.rpow_add hx]
  ring

theorem EndSmall.sub (h : EndSmall p f) (k : EndSmall p g) :
    EndSmall p (fun x => f x - g x) := by
  unfold EndSmall at *
  simpa only [smul_sub,sub_zero] using h.sub k

theorem EndSmall.add (h : EndSmall p f) (k : EndSmall p g) :
    EndSmall p (fun x => f x + g x) := by
  unfold EndSmall at *
  simpa only [smul_add,add_zero] using h.add k

theorem EndSmall.const_mul (h : EndSmall p f) (c : ℝ) :
    EndSmall p (fun x => c * f x) := by
  unfold EndSmall at *
  simpa only [smul_eq_mul,mul_zero,mul_left_comm c] using h.const_mul c

theorem small_sum {ι : Type*} [Fintype ι] {v : ι → SpatialPoint → ℝ}
    (h : ∀ i, EndSmall p (v i)) : EndSmall p (fun x => ∑ i, v i x) := by
  unfold EndSmall at *
  simpa only [Finset.sum_const_zero,Finset.smul_sum] using
    tendsto_finsetSum (a:=fun _ => (0:ℝ)) Finset.univ (fun i _ => h i)

theorem EndSmall.radial_factor (h : EndSmall p f) (i : SpatialIndex) :
    EndSmall p (fun x => f x * (x i / ‖x‖)) := by
  apply h.mono
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [norm_div,Real.norm_of_nonneg hx.le,div_le_iff₀ hx,one_mul]
  exact PiLp.norm_apply_le _ _

end JSPPenrose.FixedProfileJet.Exterior
