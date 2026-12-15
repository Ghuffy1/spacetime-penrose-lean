import JSPPenrose.RobinsonFlux
import JSPPenrose.RobinsonEndpoint

/-! The Robinson defect vanishes without a boundary term at possible interior zero surfaces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

variable {δ a b c s k : ℝ}

universe u
variable {X : Type u} [TopologicalSpace X]
variable [MeasurableSpace X] {R : Region X} {μ : Measure X}
variable [T2Space X] [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ]

namespace Flux
variable (F : Flux R μ)
include F

lemma weight_mass (hd : 0 < δ) (hu : δ ≤ 1/10) :
    Integrable (weight R δ) μ ∧ (∫ x, weight R δ x ∂μ) = 4 * R.total μ := by
  have h₁ := R.density_int μ hd hd (by linarith)
  have h₂ := R.density_int μ (by linarith : 0 < 1 - 4*δ) hd (by linarith)
  have h₃ := R.density_int μ (by linarith : 0 < 1 - 2*δ) hd (by linarith)
  refine ⟨(h₁.add (h₂.const_mul 2)).add h₃, ?_⟩
  unfold weight
  have h₁₂ : Integrable (fun x => density δ δ (R.s x) * R.H x +
      2 * (density (1-4*δ) δ (R.s x) * R.H x)) μ := h₁.add (h₂.const_mul 2)
  rw [integral_add h₁₂ h₃, integral_add h₁ (h₂.const_mul 2),
    integral_const_mul, F.density_total hd hd (by linarith),
    F.density_total (by linarith : 0 < 1 - 4*δ) hd (by linarith),
    F.density_total (by linarith : 0 < 1 - 2*δ) hd (by linarith)]
  ring

lemma tent_bound (hk : Endpoints R k) {ε : ℝ} (he : 0 < ε) (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/10 ∧ 4*δ ≤ a ∧
      (∫ x, tent δ (R.s x) * R.U x ∂μ) ≤ ε * (4 * R.total μ) := by
  obtain ⟨δ,hd,hu,hda,h⟩ := hk.estimate he ha
  refine ⟨δ,hd,hu,hda,?_⟩
  have hb := banded_tent hd hu
  have hb' := (hb.derivative (tent_deriv hd)).derivative (slope_deriv δ)
  have hi : Integrable (fun x => (1-R.s x)*bend δ (R.s x)*(R.Z x-k)*R.H x) μ :=
    ((((continuous_const.sub R.cs).mul ((bend_cont δ).comp R.cs)).mul
      (R.cZ.sub continuous_const)).mul R.cH).integrable_of_hasCompactSupport
      (R.support hb' fun _ ht => by simp [ht])
  obtain ⟨hw,hw'⟩ := F.weight_mass hd hu
  rw [F.centered hb (tent_deriv hd) (slope_deriv δ) (bend_smooth δ) k, ← hw', ← integral_const_mul]
  exact integral_mono hi (hw.const_mul ε) h

theorem defect_vanishes [μ.IsOpenPosMeasure] (hk : Endpoints R k) (x : X) : R.U x = 0 := by
  by_contra hne
  have hx := lt_of_le_of_ne (R.U_nn x) (Ne.symm hne)
  obtain ⟨hl,hr⟩ := R.range x
  let a := min (1/10) (min (R.s x / 4) ((1 - R.s x) / 4))
  have ha : 0 < a := by
    have hr' : 0 < 1-R.s x := sub_pos.mpr hr
    unfold a
    positivity
  have hau : a ≤ 1/10 := min_le_left _ _
  have hal : a ≤ R.s x / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have har : a ≤ (1-R.s x) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let f : ℝ → ℝ := fun s => min (tent a s) (a/2)
  have hf : Banded f := (banded_tent ha hau).of_zero fun _ h => by
    simp [f,h]
    positivity
  have htc : Continuous (tent a) := continuous_iff_continuousAt.mpr
    fun s => (tent_deriv ha s).continuousAt
  have hfc : Continuous f := htc.min continuous_const
  have hfi := R.integrate_test μ hf hfc R.cU
  have hfn : ∀ y, 0 ≤ f (R.s y) * R.U y := fun y =>
    mul_nonneg (le_min (tent_nonneg ha hau _) (by positivity)) (R.U_nn y)
  have hfp : 0 < f (R.s x) := lt_min
    (lt_of_lt_of_le (by linarith : 0 < R.s x - 2*a)
      (tent_middle ha (by linarith) (by linarith))) (by positivity)
  let I := ∫ y, f (R.s y) * R.U y ∂μ
  have hi : 0 < I := integral_pos_of_integrable_nonneg_ne_zero
    ((hfc.comp R.cs).mul R.cU) hfi hfn (mul_pos hfp hx).ne'
  have ht := R.total_nonneg μ
  have hd : 0 < 4*R.total μ + 1 := by positivity
  let ε := I / (4 * R.total μ + 1)
  have he : 0 < ε := div_pos hi hd
  obtain ⟨δ,hδ,hu,hda,h⟩ := F.tent_bound hk he ha
  have hδc : Continuous (tent δ) := continuous_iff_continuousAt.mpr
    fun s => (tent_deriv hδ s).continuousAt
  have hδi := R.integrate_test μ (banded_tent hδ hu) hδc R.cU
  have him : I ≤ ε * (4 * R.total μ) := by
    apply le_trans _ h
    apply integral_mono hfi hδi
    intro y
    apply mul_le_mul_of_nonneg_right _ (R.U_nn y)
    by_cases hy : R.s y ∈ Icc a (1-a)
    · apply (min_le_right _ _).trans
      apply le_trans _ (tent_middle hδ (by linarith [hy.1]) (by linarith [hy.2]))
      linarith [hy.1]
    · exact (min_le_left _ _).trans ((tent_vanish ha hau hy).le.trans (tent_nonneg hδ hu _))
  have hi' : ε * (4 * R.total μ + 1) = I := div_mul_cancel₀ _ hd.ne'
  linarith only [hi',him,he]

end Flux
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
