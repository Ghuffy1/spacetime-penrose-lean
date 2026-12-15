import JSPPenrose.LocalIntegralZero

/-! Varying integrable majorants. A fixed truncation handles the bounded part and the excess has small integral. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

variable {X I : Type*} [MeasurableSpace X] {μ : Measure X}

theorem in_measure_of_positive_integral {l : Filter I} (g : I → X → ℝ)
    (ig : ∀ i, Integrable (g i) μ) (ng : ∀ i, ∀ᵐ x ∂μ, 0 ≤ g i x)
    (hg : Tendsto (fun i => ∫ x, g i x ∂μ) l (𝓝 0)) :
    TendstoInMeasure μ g l (fun _ => 0) := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have h := ENNReal.tendsto_ofReal hg
  rw [ENNReal.ofReal_zero] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  change ENNReal.ofReal (∫ x, g i x ∂μ) = eLpNorm (g i - 0) 1 μ
  rw [sub_zero,eLpNorm_one_eq_lintegral_eNorm (ig i).aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal (ig i) (ng i)]
  apply lintegral_congr_ae
  filter_upwards [ng i] with x hx
  exact (Real.eNorm_eq_ofReal hx).symm

theorem integral_zero_with_remainder [IsFiniteMeasure μ] {l : Filter I} [l.IsCountablyGenerated]
    (f g : I → X → ℝ) (C K : ℝ) (hc : 0 ≤ C) (hk : 0 ≤ K)
    (if' : ∀ i, Integrable (f i) μ) (ig : ∀ i, Integrable (g i) μ)
    (nn : ∀ i, ∀ᵐ x ∂μ, 0 ≤ f i x ∧ 0 ≤ g i x ∧ f i x ≤ C + K * g i x)
    (hg : Tendsto (fun i => ∫ x, g i x ∂μ) l (𝓝 0))
    (lim : ∀ s : ℕ → I, Tendsto s atTop l → ∀ᵐ x ∂μ,
      Tendsto (fun n => g (s n) x) atTop (𝓝 0) →
      Tendsto (fun n => f (s n) x) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, f i x ∂μ) l (𝓝 0) := by
  let a (i : I) (x : X) := min (f i x) C
  have ia (i : I) : Integrable (a i) μ := (if' i).inf (integrable_const C)
  have ga := in_measure_of_positive_integral g ig (fun i => (nn i).mono fun _ h => h.2.1) hg
  have ha : Tendsto (fun i => ∫ x, a i x ∂μ) l (𝓝 0) := by
    apply tendsto_of_subseq_tendsto
    intro s hs
    obtain ⟨m,hm,ae⟩ := (ga.comp hs).exists_seq_tendsto_ae
    let t := s ∘ m
    have ht : Tendsto t atTop l := hs.comp hm.tendsto_atTop
    refine ⟨m,?_⟩
    have h : Tendsto (fun n => ∫ x, a (t n) x ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => C)
      · exact fun n => (ia _).aestronglyMeasurable
      · exact integrable_const C
      · intro n
        filter_upwards [nn (t n)] with x hx
        rw [Real.norm_of_nonneg (show 0 ≤ a (t n) x from le_min hx.1 hc)]
        exact min_le_right _ _
      · filter_upwards [lim t ht,ae] with x hx hx'
        simpa only [min_eq_left hc] using (hx hx').min (tendsto_const_nhds (x := C))
    simpa only [t,Function.comp_apply,integral_zero] using h
  have hb := ha.add (hg.const_mul K)
  rw [mul_zero,add_zero] at hb
  apply squeeze_zero (fun i => integral_nonneg_of_ae ((nn i).mono fun _ h => h.1)) _ hb
  intro i
  rw [← integral_const_mul,← integral_add (ia i) ((ig i).const_mul K)]
  apply integral_mono_ae (if' i) ((ia i).add ((ig i).const_mul K))
  filter_upwards [nn i] with x hx
  change f i x ≤ min (f i x) C + K * g i x
  rw [← min_add_add_right]
  exact le_min (le_add_of_nonneg_right (mul_nonneg hk hx.2.1)) hx.2.2

end JSPPenrose.CompactFlatHessian
