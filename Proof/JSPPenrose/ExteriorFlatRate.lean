import JSPPenrose.ExteriorRadialTrace
import JSPPenrose.ExteriorPowers

/-! Quantitative convergence of the principal matrix relative to the flat state at the variable height. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology

theorem transfer_rate {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p : E} {x y : ℕ → E}
    {a : ℕ → ℝ} (hf : ContDiffAt ℝ 1 f p) (hx : Tendsto x atTop (𝓝 p))
    (hy : Tendsto y atTop (𝓝 p)) (hs : Tendsto (fun i => a i • (x i - y i)) atTop (𝓝 0)) :
    Tendsto (fun i => a i • (f (x i) - f (y i))) atTop (𝓝 0) := by
  obtain ⟨C,U,hU,h⟩ := hf.exists_lipschitzOnWith
  have lim := hs.norm.const_mul (C:ℝ)
  rw [norm_zero,mul_zero] at lim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [hx.eventually hU,hy.eventually hU] with i hxi hyi
  have ht := h.dist_le_mul _ hxi _ hyi
  rw [dist_eq_norm,dist_eq_norm] at ht
  rw [norm_smul,norm_smul,mul_left_comm (C:ℝ)]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

theorem metric_rate {p d : ℝ} {g : TensorField}
    (h : TensorDecay 2 p (fun y => g y - 1)) (hd : d < p) :
    Tendsto (fun y => ‖y‖^d • (g y - 1)) (cocompact SpatialPoint) (𝓝 0) := by
  obtain ⟨C,_,R,hR,bound⟩ := h
  have lim := (radial_zero (sub_pos.mpr hd)).const_mul C
  rw [mul_zero] at lim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with x hx
  have h₁ : ‖g x - 1‖ ≤ C*‖x‖^(-p) := by
    simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero] using bound 0 (by decide) x hx
  rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine (mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg (norm_nonneg _) d)).trans_eq ?_
  rw [radial,mul_left_comm,← Real.rpow_add (hR.trans hx),show d + -p = -(p-d) by ring]

theorem mat_rate (n : ℝ) (hn : 0 < n) {u : ℕ → State} {t : ℝ} {a : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 (flat t)))
    (hg : Tendsto (fun i => a i • ((u i).1-1)) atTop (𝓝 0))
    (hv : Tendsto (fun i => a i • (u i).2.2) atTop (𝓝 0)) :
    Tendsto (fun i => a i • (mat n hn (u i)-1)) atTop (𝓝 0) := by
  have hy : Tendsto (fun i => flat (u i).2.1) atTop (𝓝 (flat t)) :=
    tendsto_const_nhds.prodMk_nhds (hu.snd_nhds.fst_nhds.prodMk_nhds tendsto_const_nhds)
  have h : Tendsto (fun i => a i • (u i - flat (u i).2.1)) atTop (𝓝 0) := by
    have z := hg.prodMk_nhds ((tendsto_const_nhds (x:=(0:ℝ))).prodMk_nhds hv)
    refine z.congr fun i => ?_
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change (0:ℝ) = a i • ((u i).2.1 - (u i).2.1)
      rw [sub_self,smul_zero]
    · change a i • (u i).2.2 = a i • ((u i).2.2 - 0)
      rw [sub_zero]
  have lim := transfer_rate ((coefficients_smooth n hn t).1.of_le (by simp)) hu hy h
  simpa only [mat_flat] using lim

end JSPPenrose.FixedProfileJet.Exterior
