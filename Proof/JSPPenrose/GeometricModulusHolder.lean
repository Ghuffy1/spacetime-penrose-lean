module

public import JSPPenrose.OscillationIteration
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
A geometric local modulus gives a power-law modulus. At a dyadic scale
equality is handled by a positive radius slack followed by continuity
of the real power function.
-/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter Set Metric
open scoped Topology

theorem holder_bound_of_geometric_modulus
    {X : Type*} [MetricSpace X] {domain : Set X} {function : X → ℝ}
    {radius scale rate bound amplitude : ℝ}
    (hradius : 0 < radius) (hscale : 0 < scale) (hscaleSmall : scale < 1)
    (hrate : 0 < rate) (hrateSmall : rate < 1)
    (hbound : 0 ≤ bound) (hamplitude : 0 ≤ amplitude)
    (hglobal : ∀ x ∈ domain, ∀ y ∈ domain, |function y - function x| ≤ amplitude)
    (hlocal : ∀ x ∈ domain, ∀ y ∈ domain, ∀ index,
      dist y x < radius * scale ^ index →
        |function y - function x| ≤ bound * rate ^ index) :
    ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
      ∀ x ∈ domain, ∀ y ∈ domain,
        |function y - function x| ≤ constant * dist y x ^ exponent := by
  obtain ⟨exponent, hexponent, hpower⟩ :=
    exists_geometric_holder_exponent hscale hscaleSmall hrate hrateSmall
  let constant := (bound / rate + amplitude) / radius ^ exponent
  have hradiusPower : 0 < radius ^ exponent := Real.rpow_pos_of_pos hradius _
  have hconstant : 0 ≤ constant := by dsimp only [constant]; positivity
  have hlocalConstant : bound / rate ≤ constant * radius ^ exponent := by
    dsimp only [constant]
    rw [div_mul_cancel₀ _ hradiusPower.ne']
    exact le_add_of_nonneg_right hamplitude
  have hglobalConstant : amplitude ≤ constant * radius ^ exponent := by
    dsimp only [constant]
    rw [div_mul_cancel₀ _ hradiusPower.ne']
    exact le_add_of_nonneg_left (div_nonneg hbound hrate.le)
  refine ⟨exponent, hexponent, constant, hconstant, ?_⟩
  intro x hx y hy
  by_cases hequal : y = x
  · subst y
    simp only [sub_self, abs_zero, dist_self, Real.zero_rpow hexponent.ne', mul_zero, le_refl]
  have hdistance : 0 < dist y x := dist_pos.mpr hequal
  by_cases hnear : dist y x < radius
  · have hslack (delta : ℝ) (hdelta : 0 < delta) :
        |function y - function x| ≤ constant * (dist y x + delta) ^ exponent := by
      by_cases hdeltaNear : dist y x + delta ≤ radius
      · have hratioPositive : 0 < (dist y x + delta) / radius := div_pos (by linarith) hradius
        have hratioSmall : (dist y x + delta) / radius ≤ 1 :=
          (div_le_one hradius).mpr hdeltaNear
        obtain ⟨index, hnext, hcurrent⟩ :=
          exists_nat_pow_near_of_lt_one hratioPositive hratioSmall hscale hscaleSmall
        have hinside : dist y x < radius * scale ^ index := by
          have hscaled := (div_le_iff₀ hradius).mp hcurrent
          nlinarith
        have hnextScaled : radius * scale ^ (index + 1) < dist y x + delta := by
          have hscaled := (lt_div_iff₀ hradius).mp hnext
          nlinarith
        have hpowerBound : radius ^ exponent * rate ^ (index + 1) ≤
            (dist y x + delta) ^ exponent := by
          calc
            radius ^ exponent * rate ^ (index + 1) =
                (radius * scale ^ (index + 1)) ^ exponent := by
              rw [Real.mul_rpow hradius.le (pow_nonneg hscale.le _),
                ← Real.rpow_pow_comm hscale.le exponent, hpower]
            _ ≤ (dist y x + delta) ^ exponent :=
              Real.rpow_le_rpow (mul_nonneg hradius.le (pow_nonneg hscale.le _)) hnextScaled.le hexponent.le
        calc
          |function y - function x| ≤ bound * rate ^ index := hlocal x hx y hy index hinside
          _ = (bound / rate) * rate ^ (index + 1) := by
            rw [pow_succ]
            field_simp [hrate.ne'] <;> ring
          _ ≤ (constant * radius ^ exponent) * rate ^ (index + 1) :=
            mul_le_mul_of_nonneg_right hlocalConstant (pow_nonneg hrate.le _)
          _ ≤ constant * (dist y x + delta) ^ exponent := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hpowerBound hconstant
      · have hradiusLe : radius ≤ dist y x + delta := (lt_of_not_ge hdeltaNear).le
        exact (hglobal x hx y hy).trans (hglobalConstant.trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hradius.le hradiusLe hexponent.le) hconstant))
    have hslackLimit : Tendsto (fun delta : ℝ => constant * (dist y x + delta) ^ exponent)
        (𝓝[>] 0) (𝓝 (constant * dist y x ^ exponent)) := by
      have hcontinuous : ContinuousAt (fun delta : ℝ => constant * (dist y x + delta) ^ exponent) 0 :=
        ((Real.continuous_rpow_const hexponent.le).continuousAt.comp
          (continuousAt_const.add continuousAt_id)).const_mul constant
      simpa only [add_zero] using! hcontinuous.tendsto.mono_left nhdsWithin_le_nhds
    have hpositive : ∀ᶠ delta : ℝ in 𝓝[>] 0, 0 < delta := self_mem_nhdsWithin
    exact ge_of_tendsto hslackLimit (hpositive.mono fun delta hdelta => hslack delta hdelta)
  · exact (hglobal x hx y hy).trans (hglobalConstant.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hradius.le (le_of_not_gt hnear) hexponent.le) hconstant))

end

end JSPPenrose.DeGiorgi
