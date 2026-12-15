module
public import JSPPenrose.LocalLpEnergy
public import EllipticPdes.Embedding.Morrey
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
namespace JSPPenrose.LocalLpFreezing
open MeasureTheory Filter Set EllipticPdes EllipticPdes.Regularity EllipticPdes.Sobolev Metric
open scoped ENNReal NNReal ContDiff Topology

theorem exists_partial_at_origin_c2 :
    ∃ C : ℝ≥0, ∀ (j : Fin 3) (u : E → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ (m M : ℝ), (∀ x ∈ ball (0:E) 1, |u x-m| ≤ M) →
      |partialD j u 0| ≤ 4*M+C*(eLpNorm (fderiv ℝ (partialD j u)) 4
        (volume.restrict (ball (0:E) 1))).toReal := by
  obtain ⟨C,hC⟩ := Embedding.exists_holderOnWith_of_hasWeakFDerivOn (E:=E) (F:=ℝ)
    (μ:=volume) (d:=3) (p:=4) finrank_euclideanSpace_fin (by decide) (by norm_num) (0:E) (r:=1) (by norm_num)
  refine ⟨C,?_⟩
  intro j u hu hc m M hvalue
  let v := partialD j u
  have hv : ContDiff ℝ 1 v :=
    (hu.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
  have hvc : HasCompactSupport v := hasCompactSupport_partialD hc j
  have hder := (hv.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (μ:=volume)
    (p:=ENNReal.ofReal 4) (hvc.fderiv (𝕜:=ℝ))
  obtain ⟨rep,hrep,hholder⟩ := hC v (fderiv ℝ v)
    (hv.continuous.integrable_of_hasCompactSupport hvc).integrableOn (hder.restrict _)
    (hasWeakFDerivOn_fderiv hv.contDiffOn)
  have heq := Measure.eqOn_open_of_ae_eq hrep isOpen_ball (hholder.continuousOn (by
    norm_num [Embedding.morreyExponent])) hv.continuous.continuousOn
  let x : E := 0
  have hx : x ∈ ball (0:E) (1/2 : ℝ) := mem_ball_self (by norm_num)
  let e : E := EuclideanSpace.single j 1
  let line (s : ℝ) := x + s • e
  have hdist (s : ℝ) : dist (line s) x = |s| := by
    simp [line,dist_eq_norm,norm_smul,e,PiLp.norm_single,Real.norm_eq_abs]
  have hline (s : ℝ) (hs : s ∈ Icc 0 (1/2 : ℝ)) : line s ∈ Metric.ball (0:E) 1 := by
    change dist (line s) x < 1
    rw [hdist,abs_of_nonneg hs.1]
    linarith only [hs.2]
  have hzero : line 0 = x := by simp [line]
  have hxc : x ∈ Metric.ball (0:E) 1 := hzero ▸ hline 0 (by constructor <;> norm_num)
  have half_in : line (1/2) ∈ Metric.ball (0:E) 1 := hline _ (by constructor <;> norm_num)
  have hdline (s : ℝ) : HasDerivAt line e s := by
    change HasDerivAt (fun t : ℝ => x + t • e) e s
    rw [hasDerivAt_const_add_iff]
    simpa only [one_smul] using (hasDerivAt_id' s).smul_const e
  have hdcomp (s : ℝ) : HasDerivAt (fun t => u (line t)) (v (line s)) s :=
    (hu.differentiable (by simp) (line s)).hasFDerivAt.comp_hasDerivAt s (hdline s)
  obtain ⟨s, hs, hmean⟩ := exists_hasDerivAt_eq_slope (fun t => u (line t))
    (fun s => v (line s)) (a := 0) (b := 1/2) (by norm_num)
    ((continuous_iff_continuousAt.mpr fun s => (hdcomp s).continuousAt).continuousOn)
    (fun s _ => hdcomp s)
  simp only [hzero,sub_zero] at hmean
  have hval_diff : |u (line (1/2)) - u x| ≤ 2 * M := by
    calc
      _ = |(u (line (1/2))-m) + -(u x-m)| := by congr 1; ring
      _ ≤ |u (line (1/2))-m| + |-(u x-m)| := abs_add_le .. 
      _ ≤ 2 * M := by rw [abs_neg]; linarith [hvalue _ half_in,hvalue x hxc]
  have hsval : |v (line s)| ≤ 4 * M := by rw [hmean,abs_div]; norm_num; linarith
  have hstep : dist x (line s) ≤ 1 := by
    rw [dist_comm, hdist, abs_of_pos hs.1]; linarith [hs.2]
  have hd := hholder.dist_le_of_le hxc (hline s ⟨hs.1.le,hs.2.le⟩) hstep
  rw [heq hxc, heq (hline s ⟨hs.1.le,hs.2.le⟩)] at hd
  norm_num only [ENNReal.ofReal_ofNat] at hd
  simp only [Real.dist_eq,Real.one_rpow,mul_one,NNReal.coe_mul,
    ENNReal.coe_toNNReal_eq_toReal] at hd

  calc
    |v x| = |(v x - v (line s)) + v (line s)| := by rw [sub_add_cancel]
    _ ≤ |v x-v (line s)| + |v (line s)| := abs_add_le ..
    _ ≤ _ := by linarith only [hd,hsval]


/-- The pointwise estimate with a common constant at every center. -/
theorem pointwise_partial_from_energy_c2 :
    ∃ C : ℝ≥0, ∀ (φ : E → ℝ), ContDiff ℝ 2 φ → HasCompactSupport φ →
    ∀ (m T : ℝ), 0 ≤ m → 0 ≤ T → (∀ x, |φ x| ≤ m) →
    (∫ x, ‖iteratedFDeriv ℝ 2 φ x‖^(4:ℕ)) ≤ T →
      ∀ j : Fin 3, ∀ x, |partialD j φ x| ≤ 4*m+C*(1+T) := by
  obtain ⟨C,hC⟩ := exists_partial_at_origin_c2
  refine ⟨C,?_⟩
  intro φ hφ hc m T hm hT hglobal hH j x
  let ψ := fun z => φ (x+z)
  have hψ : ContDiff ℝ 2 ψ := hφ.comp (contDiff_const.add contDiff_id)
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.addLeft x)
  have hp := hC j ψ hψ hψc 0 m (fun z _ => by simpa [ψ] using hglobal (x+z))
  have hshift : partialD j ψ 0 = partialD j φ x := by
    simp [ψ,partialD,fderiv_comp_add_left]
  rw [hshift] at hp
  have hHcont : Continuous (iteratedFDeriv ℝ 2 ψ) := hψ.continuous_iteratedFDeriv (by norm_num)
  have hHmem : MemLp (iteratedFDeriv ℝ 2 ψ) 4 volume :=
    hHcont.memLp_of_hasCompactSupport (hψc.iteratedFDeriv (𝕜:=ℝ) 2)
  have hLP := lpNorm_four_pow (μ:=volume) (f:=iteratedFDeriv ℝ 2 ψ) hHcont.aestronglyMeasurable
  have hi : (∫ z, ‖iteratedFDeriv ℝ 2 ψ z‖^(4:ℕ)) = ∫ z, ‖iteratedFDeriv ℝ 2 φ z‖^(4:ℕ) := by
    simp only [ψ,iteratedFDeriv_comp_add_left]
    exact integral_add_left_eq_self (μ:=volume) (fun z => ‖iteratedFDeriv ℝ 2 φ z‖ ^ (4:ℕ)) x
  rw [hi] at hLP
  have hL : lpNorm (iteratedFDeriv ℝ 2 ψ) 4 volume ≤ 1+T := by
    by_cases hsmall : lpNorm (iteratedFDeriv ℝ 2 ψ) 4 volume ≤ 1
    · linarith
    have hpow := pow_le_pow_right₀ (le_of_not_ge hsmall) (show 1 ≤ 4 by decide)
    rw [pow_one,hLP] at hpow
    linarith only [hpow,hH]
  have hv : ContDiff ℝ 1 (partialD j ψ) := (hψ.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
  have hnorm := (eLpNorm_mono (p:=4) (μ:=volume.restrict (ball (0:E) 1))
    (hv.continuous_fderiv one_ne_zero).aestronglyMeasurable (fun y => partial_gradient_norm_le hψ j y)).trans
    (eLpNorm_mono_measure (iteratedFDeriv ℝ 2 ψ) Measure.restrict_le_self)
  exact hp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((ENNReal.toReal_mono hHmem.eLpNorm_ne_top hnorm).trans hL) C.coe_nonneg))

end JSPPenrose.LocalLpFreezing
