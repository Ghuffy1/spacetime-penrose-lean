import JSPPenrose.AMOuterSmall

/-! Compositions of graph coefficients with the square root near one. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

variable {v : ℕ → V₁} {d f : Seq} {x : V₁} {M : V₂}

theorem JW.log_one (h : JW v d f 1 0 0 x) :
    JW v d (fun n p => Real.log (f n p)) 0 0 0 x := by
  have hd := h.toJ₁.nz one_ne_zero
  have he : J₁ (fun n p => Real.log (f n p)) (Real.log 1) ((1:ℝ)⁻¹ • (0:V₁)) :=
    h.toJ₁.unary (φ:=fun _ => Real.log) (r:=fun n => (f n 0)⁻¹)
      ((h.reg.and hd).mono fun _ he => he.1.log he.2) (h.val.log one_ne_zero)
      (hd.mono fun _ hz => Real.hasDerivAt_log hz) (h.val.inv₀ one_ne_zero)
  have hk := (h.toJ₁.inv one_ne_zero).mul h.move
  refine ⟨he.rewrite Real.log_one (by simp),(hk.rewrite (by simp) (by simp)).congr ?_⟩
  filter_upwards [h.reg,hd] with n hn kn
  filter_upwards [hn.near,hn.nonzero kn] with p hp kp
  have hi (i : I) : v n i * pd i (fun z => Real.log (f n z)) p =
      (f n p)⁻¹ * (v n i * pd i (f n) p) := by
    rw [pd_unary hp (Real.hasDerivAt_log kp)]; ring
  simp only [trans,der,hi,← Finset.mul_sum]
  ring

theorem JW.exp_zero (h : JW v d f 0 0 0 x) :
    JW v d (fun n p => Real.exp (f n p)) 1 0 0 x := by
  have he := h.toJ₁.exp
  have hk := he.mul h.move
  refine ⟨he.rewrite Real.exp_zero (by simp),(hk.rewrite (by simp) (by simp)).congr ?_⟩
  filter_upwards [h.reg] with n hn
  filter_upwards [hn.near] with p hp
  have hi (i : I) : v n i * pd i (fun z => Real.exp (f n z)) p =
      Real.exp (f n p) * (v n i * pd i (f n) p) := by
    rw [pd_unary hp (Real.hasDerivAt_exp _)]; ring
  simp only [trans,der,hi,← Finset.mul_sum]
  ring

theorem sqrt_control (h : J₂ f 1 0 M) (k : JW v d f 1 0 0 x) :
    Controlled v d (fun n p => Real.sqrt (f n p)) := by
  have ht := ((J₂.fixed (1/2)).mul (h.log one_ne_zero)).exp
  have hs := (JW.fixed (1/2)).mul k.log_one
  have hz : JW v d (fun n p => 1 / 2 * Real.log (f n p)) 0 0 0 ((1/2 : ℝ) • x) :=
    hs.rewrite (by simp) (by simp) (by simp) (by simp)
  have hc : ∀ᶠ n in atTop, (fun z => Real.exp (1 / 2 * Real.log (f n z))) =ᶠ[𝓝 0]
      fun z => Real.sqrt (f n z) := by
    filter_upwards [h.reg,h.val.eventually (Ioi_mem_nhds zero_lt_one)] with n hn kn
    filter_upwards [hn.smooth.continuousAt.eventually (Ioi_mem_nhds kn)] with p hp
    change 0 < f n p at hp
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hp,mul_comm]
  exact controlled (ht.congr hc) (hz.exp_zero.congr hc).move

end JSPPenrose.AMOuter.Curvature
