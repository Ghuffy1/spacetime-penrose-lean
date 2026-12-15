import JSPPenrose.PolarIntegration
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A one-dimensional Dirichlet energy bound on a ray.
We use Lipschitz functions, so crossing points introduced by sorting two profiles
do not require regular value assumptions. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000

theorem same_deriv_ae {p q : ℝ → ℝ} {L K : ℝ≥0}
    (hp : LipschitzWith L p) (hq : LipschitzWith K q) :
    ∀ᵐ t, p t = q t → deriv p t = deriv q t := by
  let s := {t | p t = q t}
  have hz := (countable_setOfPred_isolated_right_within (s := s)).measure_zero
    (volume : Measure ℝ)
  filter_upwards [hp.ae_differentiableAt_real,hq.ae_differentiableAt_real,
    compl_mem_ae_iff.mpr hz] with t ht ht' hne he
  have : (𝓝[s ∩ Ioi t] t).NeBot := ⟨fun hb => hne ⟨he,hb⟩⟩
  have hle : 𝓝[s ∩ Ioi t] t ≤ 𝓝[≠] t :=
    nhdsWithin_mono _ (fun u hu => ne_of_gt hu.2)
  have hs : slope p t =ᶠ[𝓝[s ∩ Ioi t] t] slope q t := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [slope_def_field,slope_def_field,he,(show p u = q u from hu.1)]
  exact tendsto_nhds_unique ((ht.hasDerivAt.tendsto_slope.mono_left hle).congr' hs)
    (ht'.hasDerivAt.tendsto_slope.mono_left hle)

theorem integral_lipschitz_deriv {p : ℝ → ℝ} {L : ℝ≥0}
    (hp : LipschitzWith L p) (a b : ℝ) :
    (∫ t in a..b, deriv p t) = p b - p a := by
  let Q := fun h t : ℝ => h⁻¹ * (p (t+h) - p t)
  have hlim : Tendsto (fun h => ∫ t in a..b, Q h t) (𝓝[≠] 0)
      (𝓝 (∫ t in a..b, deriv p t)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ => (L:ℝ))
    · have hc := hp.continuous
      exact Eventually.of_forall fun h => (show Continuous (Q h) by unfold Q; fun_prop).aestronglyMeasurable
    · apply Eventually.of_forall
      intro h
      apply Eventually.of_forall
      intro x _
      have hm := hp.dist_le_mul (x+h) x
      rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left] at hm
      rw [show Q h x = _ from rfl,norm_mul,norm_inv]
      calc
        _ ≤ ‖h‖⁻¹ * ((L : ℝ) * ‖h‖) := mul_le_mul_of_nonneg_left hm (by positivity)
        _ ≤ L := by
          by_cases h0 : h = 0
          · simp [h0]
          · have hh : 0 < ‖h‖ := norm_pos_iff.mpr h0
            exact le_of_eq (by field_simp)
    · exact intervalIntegrable_const
    · filter_upwards [hp.ae_differentiableAt_real] with t ht _
      exact ht.hasDerivAt.tendsto_slope_zero
  have hc := hp.continuous
  have hF (x : ℝ) : HasDerivAt (fun t => ∫ y in (0:ℝ)..t, p y) (p x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  apply tendsto_nhds_unique hlim
  apply ((hF b).tendsto_slope_zero.sub (hF a).tendsto_slope_zero).congr
  intro h
  unfold Q
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((show Continuous (fun x => p (x+h)) by fun_prop).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right]
  have hb := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (0:ℝ) a (μ := volume)) (hc.intervalIntegrable a b)
  have hh := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (0:ℝ) (a+h) (μ := volume)) (hc.intervalIntegrable (a+h) (b+h))
  simp only [smul_eq_mul]
  rw [← hb, ← hh]
  ring

theorem one_ray_lower {p g : ℝ → ℝ} {L : ℝ≥0} (hp : LipschitzWith L p)
    (hlim : Tendsto p atTop (𝓝 0)) (hg : IntegrableOn g (Ioi 0))
    (hn : ∀ x, 0 ≤ g x) (hd : ∀ᵐ x, x^2 * (deriv p x)^2 ≤ g x)
    {r : ℝ} (hr : 0 < r) : r*(p r)^2 ≤ ∫ x in Ioi (0:ℝ), g x := by
  let k := r * p r
  have hbound (b : ℝ) (hb : r < b) :
      (-2*k)*(p b - p r) ≤ (∫ x in Ioi (0:ℝ), g x) + k^2/r := by
    have hb0 := hr.trans hb
    have hg' : IntervalIntegrable g volume r b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
        (hg.mono_set fun _ hx => hr.trans hx.1)
    have hsub : (∫ x in r..b, g x) ≤ ∫ x in Ioi (0:ℝ), g x := by
      rw [intervalIntegral.integral_of_le hb.le]
      exact setIntegral_mono_set hg (Eventually.of_forall hn)
        (Eventually.of_forall fun _ hx => hr.trans hx.1)
    have hpow : IntervalIntegrable (fun x : ℝ => k^2/x^2) volume r b := by
      exact (continuousOn_const.div (continuousOn_id.pow 2) (by
        intro x hx
        rw [uIcc_of_le hb.le] at hx
        exact pow_ne_zero _ (hr.trans_le hx.1).ne')).intervalIntegrable
    have heq : (∫ x in r..b, k^2/x^2) = -k^2/b - (-k^2/r) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => -k^2/x) _ hpow
      intro x hx
      rw [uIcc_of_le hb.le] at hx
      have hx0 := hr.trans_le hx.1
      convert (hasDerivAt_const x (-(k^2))).div (hasDerivAt_id' x) hx0.ne' using 1
      ring
    have hd' : IntervalIntegrable (deriv p) volume r b := by
      apply IntervalIntegrable.mono_fun (intervalIntegrable_const (c := (L:ℝ)))
        (aestronglyMeasurable_deriv _ _)
      filter_upwards with x
      simpa only [Real.norm_of_nonneg L.coe_nonneg] using norm_deriv_le_of_lipschitz (x₀ := x) hp
    rw [← integral_lipschitz_deriv hp r b,← intervalIntegral.integral_const_mul]
    calc
      _ ≤ ∫ x in r..b, (g x + k^2/x^2) := by
        apply intervalIntegral.integral_mono_ae_restrict hb.le
          (hd'.const_mul _) (hg'.add hpow)
        filter_upwards [ae_restrict_of_ae hd,ae_restrict_mem measurableSet_Icc] with x hx hi
        have hpos := hr.trans_le hi.1
        have he := sq_nonneg (x^2 * deriv p x + k)
        field_simp
        nlinarith only [he,mul_le_mul_of_nonneg_left hx (sq_nonneg x)]
      _ ≤ _ := by
        rw [intervalIntegral.integral_add hg' hpow, heq]
        rw [neg_div,neg_div]
        exact add_le_add hsub (by linarith [div_nonneg (sq_nonneg k) hb0.le])
  have h := le_of_tendsto ((hlim.sub_const (p r)).const_mul (-2*k))
    ((eventually_gt_atTop r).mono hbound)
  dsimp [k] at h
  have hh : (r*p r)^2/r = r*(p r)^2 := by field_simp
  rw [hh] at h
  linarith only [h]

end JSPPenrose.BrayHalf

