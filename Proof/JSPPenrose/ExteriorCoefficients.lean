import JSPPenrose.ExteriorState

/-! Both equations have the same principal matrix, up to a strictly positive scalar factor. Control its derivatives in the region of small slopes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open CoupledWarp

variable (n : ℝ) (hn : 0 < n)

theorem factor_pos (s : State) (hs : 0 < s.1.det) : 0 < factor n hn s := by
  unfold factor vol conformalWeight
  exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hs))
    (mul_pos (mul_pos (Real.exp_pos _) (profileLapse_pos _ _))
      (Real.sqrt_pos.mpr (denominator_pos _ _ _ _)))

theorem factor_flat (t : ℝ) : 0 < factor n hn (flat t) :=
  factor_pos n hn _ (by simp [flat])

theorem coefficients_smooth (t : ℝ) :
    ContDiffAt ℝ ∞ (mat n hn) (flat t) ∧ ContDiffAt ℝ ∞ (mass n hn) (flat t) ∧
    ContDiffAt ℝ ∞ (factor n hn) (flat t) ∧ ContDiffAt ℝ ∞ (fluxMat n hn) (flat t) := by
  let I := fun s : State => s.1⁻¹
  have hi : ContDiffAt ℝ ∞ I (flat t) := inverse_at_flat t
  have hr : ContDiffAt ℝ ∞ reduced (flat t) :=
    (contDiffAt_fst.comp _ contDiffAt_snd).prodMk (contDiffAt_const.prodMk
      ((contDiffAt_snd.comp _ contDiffAt_snd).prodMk contDiffAt_const))
  obtain ⟨_,_,hw,hu,_,hc⟩ := scalar_fields_contDiffAt I reduced n hn hi hr
    ((inverse_positive t).mono fun s h => h _)
  have hgrad : ContDiffAt ℝ ∞ (fun s => gradient (I s) (reduced s)) (flat t) := by
    apply contDiffAt_pi.mpr
    intro i
    change ContDiffAt ℝ ∞ (fun s => ∑ j, I s i j * (reduced s).2.2.1 j) (flat t)
    exact ContDiffAt.sum fun j _ =>
      ((contDiffAt_pi.mp (contDiffAt_pi.mp hi i)) j).mul (contDiffAt_pi.mp hr.snd.snd.fst j)
  have hv : ContDiffAt ℝ ∞ (fun s => vecMulVec (gradient (I s) (reduced s))
      (gradient (I s) (reduced s))) (flat t) :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      (contDiffAt_pi.mp hgrad i).mul (contDiffAt_pi.mp hgrad j)
  have hm : ContDiffAt ℝ ∞ (mat n hn) (flat t) := hi.sub (hc.smul hv)
  have hf : ContDiffAt ℝ ∞ (factor n hn) (flat t) := (contDiffAt_const.mul (vol_smooth t)).mul hu
  exact ⟨hm,hw.inv (EndBarrier.flux_range _ n hn _).1.ne',hf,hf.smul hm⟩

end JSPPenrose.FixedProfileJet.Exterior
