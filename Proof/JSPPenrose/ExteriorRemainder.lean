import JSPPenrose.ExteriorSourcedEquation
import JSPPenrose.ExteriorCoefficients

/-! The nonquadratic part of the normalized source vanishes in the flat small-slope limit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

theorem slopeSq_continuous : Continuous (fun p : CovariantTensor × CartesianPoint => slopeSq p.1 p.2) := by
  simp only [slopeSq,Matrix.mulVec,dotProduct]
  fun_prop

variable (D : Parameters)

theorem Parameters.weight_continuous (t : ℝ) :
    ContinuousAt D.weight (flat t) ∧ ContinuousAt D.lossAmplitude (flat t) := by
  have hr : ContDiffAt ℝ ∞ reduced (flat t) :=
    (contDiffAt_fst.comp _ contDiffAt_snd).prodMk (contDiffAt_const.prodMk
      ((contDiffAt_snd.comp _ contDiffAt_snd).prodMk contDiffAt_const))
  obtain ⟨hh,_,hw,_⟩ := scalar_fields_contDiffAt _ _ D.n D.hn (inverse_at_flat t) hr
    ((inverse_positive t).mono fun s h => h _)
  exact ⟨hw.continuousAt,(D.continuous.continuousAt.comp
    (continuousAt_const.mul (hh.continuousAt.add continuousAt_const))).mul continuousAt_const⟩

theorem Parameters.remainder_limit {ι : Type*} {l : Filter ι}
    {s : ι → State} {u : ι → CartesianPoint} {q r : ι → ℝ} {t a : ℝ}
    (hs : Tendsto s l (𝓝 (flat t))) (hu : Tendsto u l (𝓝 0))
    (hq : Tendsto q l (𝓝 0)) (hr : Tendsto r l (𝓝 a)) :
    Tendsto (fun i => D.remainder (s i) (u i) (q i) (r i)) l (𝓝 0) := by
  have hw := (D.weight_continuous t).1.tendsto.comp hs
  have ha := (D.weight_continuous t).2.tendsto.comp hs
  have hf := (coefficients_smooth D.n D.hn t).2.2.1.continuousAt.tendsto.comp hs
  have hi := (inverse_at_flat t).continuousAt.tendsto.comp hs
  have h0 : Tendsto (fun i => slopeSq (s i).1⁻¹ (u i)) l (𝓝 0) := by
    have h := (slopeSq_continuous.tendsto _).comp (hi.prodMk_nhds hu)
    simpa only [slopeSq,Function.comp_def,zero_dotProduct,max_self] using h
  have h := (hf.div_const 4).mul (((tendsto_const_nhds (x:=D.κ) |>.sub ha).mul hq).add
    ((hw.const_mul (D.δ*D.τ) |>.sub ((ha.mul (hw.pow 2)).mul hr)).mul h0))
  simpa only [mul_zero,add_zero,remainder,Function.comp_apply] using h

end JSPPenrose.FixedProfileJet.Exterior
