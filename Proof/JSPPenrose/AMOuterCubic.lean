import JSPPenrose.AMOuterDifferentiate

/-! The cubic term in the contracted second derivative of the graph equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

variable {R : Coefficients} {h : Seq} {A : V₂} {T : V₃}

theorem Frame.error_limit (F : Frame R h A T) (i j k l : I) :
    Lim (diffError R h i j k l) (A k l * correction A k l i j) := by
  have ht := (((F.curv k l).val.mul ((F.metric k l).hlim i j)).add
    (((F.metric k l).pdlim i).mul ((F.curv k l).pdlim j))).add
    (((F.curv k l).pdlim i).mul ((F.metric k l).pdlim j))
  simp only [Pi.zero_apply,zero_mul,add_zero,mul_zero] at ht
  exact ht

theorem correction_contract (ha : Sym A) (i j : I) :
    ∑ k, ∑ l, A k l * correction A k l i j = -(2 * cubic A i j) := by
  have he : ∑ k, ∑ l, A k l * correction A k l i j =
      - (d₂ A (ot (A i) (A j)) + d₂ A (ot (A j) (A i))) := by
    simp only [d₂,d₁,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [correction,ot,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
    rw [ha i k,ha j l,ha j k,ha i l]
    ring
  rw [he,d₂_ot,d₂_ot,ha.mv (A j) (A i),d₁_comm (mv A (A j))]
  unfold cubic; ring

theorem Frame.cubic (F : Frame R h A T) (i j : I) :
    JL (center R) (sf h i j) (A i j) (T i j) (2 * Curvature.cubic A i j) := by
  have h0 := F.rhs.hlim i j
  have he := tendsto_finsetSum Finset.univ fun k _ =>
    tendsto_finsetSum Finset.univ fun l _ => F.error_limit i j k l
  have hl := h0.sub he
  rw [correction_contract F.sym,Pi.zero_apply,Pi.zero_apply,zero_sub,neg_neg] at hl
  refine ⟨F.curv i j,hl.congr' ?_⟩
  filter_upwards [F.reg_metric,F.smooth] with n hn kn
  change sf (equation R h) i j n 0 - _ = _
  rw [hess_equation hn kn,add_sub_cancel_left]

theorem Frame.derivative (F : Frame R h A T) (i : I) :
    JL (center R) (der h i) 0 (A i) 0 :=
  ((F.slope i).lap F.coeff).rewrite rfl rfl (F.trace₃ i)

end JSPPenrose.AMOuter.Curvature
