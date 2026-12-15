import JSPPenrose.CoordinateConstraints
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Parameter differentiability for fixed compact supports. No uniform bound on derivatives of the source is needed for smoothness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal


variable {P A : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasurableSpace A] [BorelSpace A]
    {μ : Measure A} [IsLocallyFiniteMeasure μ] {F : P → A → ℝ} {K B : Set A}

theorem smooth_compact_integral (h : ContDiff ℝ ∞ F.uncurry)
    (hk : IsCompact K) (hs : ∀ p a, a ∉ K → F p a = 0) :
    ContDiff ℝ ∞ (fun p => ∫ a, F p a ∂μ) := by
  have e : (fun p => ∫ a, F p a ∂μ) = fun p => ∫ a in K, F p a ∂μ :=
    funext fun p => (setIntegral_eq_integral_of_forall_compl_eq_zero (hs p)).symm
  rw [e]
  exact h.parametric_integral hk (Subset.rfl) hk.measure_lt_top.ne

theorem differentiate_bounded_integral (h : ContDiff ℝ ∞ F.uncurry)
    (hk : IsCompact K) (hb : B ⊆ K) (p v : P) :
    fderiv ℝ (fun q => ∫ a in B, F q a ∂μ) p v =
      ∫ a in B, fderiv ℝ (fun q => F q a) p v ∂μ := by
  have h1 : ContDiff ℝ 1 F.uncurry := h.of_le (by simp)
  have df := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (f := F)
    (univ_mem : (univ : Set P) ∈ 𝓝 p) hk
    ((measure_mono (μ := μ) hb).trans_lt hk.measure_lt_top).ne hb h1.contDiffOn
  rw [df.fderiv]
  apply ContinuousLinearMap.integral_apply
  have hc : ContinuousOn (fun z : P × A => fderiv ℝ (fun q => F q z.2) z.1)
      (univ ×ˢ K) := (h1.contDiffOn.fderiv_left isOpen_univ (n := 0)).continuousOn
  exact ((hc.comp (show ContinuousOn (fun a => (p,a)) K by fun_prop)
    (fun _ ha => ⟨mem_univ _,ha⟩)).integrableOn_compact hk).mono_set hb

theorem differentiate_compact_integral (h : ContDiff ℝ ∞ F.uncurry)
    (hk : IsCompact K) (hs : ∀ p a, a ∉ K → F p a = 0) (p v : P) :
    fderiv ℝ (fun q => ∫ a, F q a ∂μ) p v =
      ∫ a, fderiv ℝ (fun q => F q a) p v ∂μ := by
  have e : (fun q => ∫ a, F q a ∂μ) = fun q => ∫ a in K, F q a ∂μ :=
    funext fun q => (setIntegral_eq_integral_of_forall_compl_eq_zero (hs q)).symm
  rw [e,differentiate_bounded_integral h hk Subset.rfl]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro a ha
  have ea : (fun q => F q a) = fun _ => 0 := funext fun q => hs q a ha
  simp [ea]

end JSPPenrose.RestCorrection
