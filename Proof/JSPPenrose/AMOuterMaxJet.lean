import JSPPenrose.AMOuterLapJet
import JSPPenrose.EllipticMaximum

/-! Maximum test for contracted jets without bounds for the separate Hessian entries. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

variable {p : SpatialPoint} {f : Field}

theorem hess_entry (hf : Germ f p) (i j : I) :
    hess f p i j = fderiv ℝ (fderiv ℝ f) p (spatialDirection j) (spatialDirection i) := by
  have hd := (hf.smooth.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  unfold hess grad pd partialDerivative
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add,
    ContinuousLinearMap.flip_apply]

theorem hess_bound (hf : Germ f p) (hm : IsLocalMax f p) (i j : I) :
    2 * |hess f p i j| ≤ -hess f p i i - hess f p j j := by
  have hu := hm.fderiv_fderiv_nonpos (hf.smooth.of_le (by simp)) (spatialDirection i + spatialDirection j)
  have hl := hm.fderiv_fderiv_nonpos (hf.smooth.of_le (by simp)) (spatialDirection i - spatialDirection j)
  simp only [map_add,map_sub,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ← hess_entry hf,hess_sym hf j i] at hu hl
  rcases le_total 0 (hess f p i j) with h|h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos h]; linarith

theorem lap_nonpos {R : V₂} (hf : Germ f 0) (hm : IsLocalMax f 0)
    (hR : ∀ i j, |R i j - eye i j| ≤ 1/3) : lap R f ≤ 0 := by
  let H := hess f 0
  have he (i j : I) : R i j * H i j - eye i j * H i j + (H i i + H j j) / 6 ≤ 0 := by
    have h := (le_abs_self ((R i j - eye i j) * H i j))
    rw [abs_mul] at h
    have hs : 2 * |H i j| ≤ -H i i - H j j := hess_bound hf hm i j
    linarith only [h,hs,mul_le_mul_of_nonneg_right (hR i j) (abs_nonneg (H i j))]
  have hx := Finset.sum_nonpos (s:=Finset.univ) fun i _ =>
    Finset.sum_nonpos (s:=Finset.univ) fun j _ => he i j
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,
    Finset.sum_const,Finset.card_univ,I,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hx
  change (∑ i, ∑ j, R i j * H i j) ≤ 0
  have heye : ∑ i, ∑ j, eye i j * H i j = ∑ i, H i i := by simp [eye]
  rw [heye] at hx
  simp only [← Finset.mul_sum] at hx
  linarith

theorem JL.max {R : ℕ → V₂} {g : Seq} {a l : ℝ} {x : V₁}
    (h : JL R g a x l) (hr : Coeff R) (hm : ∀ᶠ n in atTop, IsLocalMax (g n) 0) :
    x = 0 ∧ l ≤ 0 := by
  constructor
  · ext i
    refine tendsto_nhds_unique (h.pdlim i) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hm] with n hn
    simp [pd,partialDerivative,hn.fderiv_eq_zero]
  · apply le_of_tendsto h.ll
    have ht (i j : I) : ∀ᶠ n in atTop, |R n i j - eye i j| ≤ 1/3 := by
      have hz := ((hr i j).sub_const (eye i j)).abs
      rw [sub_self,abs_zero] at hz
      exact hz.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1 / 3))
    filter_upwards [h.reg,hm,eventually_all.mpr fun i => eventually_all.mpr (ht i)] with n hn kn rn
    exact lap_nonpos hn kn rn

end JSPPenrose.AMOuter.Curvature
