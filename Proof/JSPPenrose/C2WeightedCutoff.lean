module
public import JSPPenrose.WeightedCutoffEquation
import all JSPPenrose.CompactQuadraticAbsorption

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
namespace JSPPenrose.LocalLpFreezing
open MeasureTheory Filter Set Finset CompactFlatHessian EllipticPdes.Regularity EllipticPdes.Sobolev
open scoped ENNReal ContDiff

theorem partial_c1_of_c2 {u : E → ℝ} (hu : ContDiff ℝ 2 u) (j : Fin 3) :
    ContDiff ℝ 1 (partialD j u) :=
  (hu.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const

theorem cutoff_gradient_integrable_c2 (η u : E → ℝ) (hη : Continuous η) (hu : ContDiff ℝ 2 u)
    (hc : HasCompactSupport η) (j : Fin 3) : Integrable (fun x => (cutPartial η u j x)^8) :=
  integrable_compact_power _ (hη.mul (partial_c1_of_c2 hu j).continuous) hc.mul_right 8 (by norm_num)

theorem weighted_diagonal_fourth_c2 {η u : E → ℝ} (hη : ContDiff ℝ (⊤:ℕ∞) η)
    (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport η) {L m : ℝ}
    (hL : 0 ≤ L) (hm : 0 ≤ m)
    (hb : ∀ x ∈ tsupport η, |η x| ≤ 1 ∧ |u x| ≤ m ∧
      (∀ i, |partialD i η x| ≤ L) ∧ (∀ i j, |partialD i (partialD j η) x| ≤ L))
    (j : Fin 3) :
    (∫ x, (η x^2*partialD j (partialD j u) x)^4) ≤ 64*((∫ x, ‖iteratedFDeriv ℝ 2 (cutProfile η u) x‖^4) +
      volume.real (tsupport η)*(cutError L m)^4 + 16*∫ x, (cutPartial η u j x)^8) := by
  classical
  let S := tsupport η
  let H (x : E) := ‖iteratedFDeriv ℝ 2 (cutProfile η u) x‖
  let G (x : E) := (cutPartial η u j x)^8
  let e := cutError L m
  have he : 0 ≤ e := by dsimp only [e,cutError]; positivity
  have hs : MeasurableSet S := (isClosed_tsupport η).measurableSet
  have hcu : HasCompactSupport (cutProfile η u) := (hc.mul_right (f':=η)).mul_right
  have hwu : ContDiff ℝ 2 (cutProfile η u) := ((hη.of_le (by simp)).mul (hη.of_le (by simp))).mul hu
  have hHc : Continuous (iteratedFDeriv ℝ 2 (cutProfile η u)) := hwu.continuous_iteratedFDeriv (by simp)
  have hH := integrable_compact_power H hHc.norm (hcu.iteratedFDeriv (𝕜:=ℝ) 2).norm 4 (by norm_num)
  have hG := cutoff_gradient_integrable_c2 η u hη.continuous hu hc j
  have hBase : Integrable (S.indicator (fun _ => e^4)) (volume : Measure E) :=
    (integrableOn_const hc.measure_ne_top).integrable_indicator hs
  have hLeft := integrable_compact_power (fun x => η x^2*partialD j (partialD j u) x)
    ((hη.continuous.pow 2).mul (((partial_c1_of_c2 hu j).continuous_fderiv one_ne_zero).clm_apply continuous_const))
    ((hc.comp_left (g:=fun t : ℝ => t^2) (by norm_num)).mul_right) 4 (by norm_num)
  have hpoint (x : E) : (η x^2 * partialD j (partialD j u) x)^4 ≤
      64*(H x^4 + S.indicator (fun _ => e^4) x + 16*G x) := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      obtain ⟨hηx,hux,hDx,hHx⟩ := hb x hx
      have h := cutoff_entry_error (hη.of_le (by simp) |>.contDiffAt) (hu.of_le (by simp) |>.contDiffAt)
        hηx hux hDx hHx j j
      have hpartial := partial_second_abs_le (hwu.of_le (by simp)) j j x
      have hs' : |η x ^ 2 * partialD j (partialD j u) x| ≤ H x + e + 2*(cutPartial η u j x)^2 := by
        change _ ≤ H x at hpartial
        change _ ≤ e + _ + _ at h
        linarith only [h,hpartial, abs_add_le (partialD j (partialD j (cutProfile η u)) x)
          (-(partialD j (partialD j (cutProfile η u)) x - η x^2*partialD j (partialD j u) x)),
          abs_sub_abs_le_abs_sub (η x^2*partialD j (partialD j u) x)
            (partialD j (partialD j (cutProfile η u)) x),
          abs_sub_comm (η x^2*partialD j (partialD j u) x) (partialD j (partialD j (cutProfile η u)) x)]
      have hv := (pow_le_pow_left₀ (abs_nonneg _) hs' 4)
      rw [(by decide : Even 4).pow_abs] at hv
      dsimp only [G]
      nlinarith only [hv, fourth_add (H x+e) (2*(cutPartial η u j x)^2),fourth_add (H x) e,
        pow_nonneg (sq_nonneg (cutPartial η u j x)) 4]
    · rw [indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport hx,zero_pow (by decide : 2 ≠ 0),zero_mul,
        zero_pow (by decide : 4 ≠ 0)]
      dsimp only [H,G]
      positivity
  have hh := integral_mono hLeft (((hH.add hBase).add (hG.const_mul 16)).const_mul 64) hpoint
  rw [integral_const_mul] at hh
  simp only [Pi.add_apply] at hh
  have hadd := integral_add (hH.add hBase) (hG.const_mul 16)
  simp only [Pi.add_apply] at hadd
  rw [hadd, integral_add hH hBase,integral_const_mul,
    integral_indicator hs, setIntegral_const, smul_eq_mul] at hh
  exact hh

end JSPPenrose.LocalLpFreezing
