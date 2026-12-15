module

public import EllipticPdes.Sobolev.Basic
public import Mathlib.MeasureTheory.Function.LpOrder

/-!
An upper or lower almost-everywhere bound survives weak L2 convergence
on a finite measure space. The positive part of the proposed violation
is an admissible L2 test and forces that violation to vanish.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace

theorem ae_le_of_weak_L2_limit
    {X : Type*} [MeasurableSpace X] {measure : Measure X} [IsFiniteMeasure measure]
    (sequence : ℕ → Lp ℝ 2 measure) (limit : Lp ℝ 2 measure) (bound : ℝ)
    (hbound : ∀ number, ∀ᵐ point ∂measure, sequence number point ≤ bound)
    (hweak : ∀ test : Lp ℝ 2 measure,
      Tendsto (fun number => inner ℝ (sequence number) test) atTop (𝓝 (inner ℝ limit test))) :
    ∀ᵐ point ∂measure, limit point ≤ bound := by
  let positiveFunction := fun point => max (limit point - bound) 0
  have hpositiveMem : MemLp positiveFunction 2 measure :=
    ((Lp.memLp limit).sub (memLp_const bound)).pos_part
  let positive := hpositiveMem.toLp positiveFunction
  have hpositive : positive =ᵐ[measure] positiveFunction := hpositiveMem.coeFn_toLp
  have hpositiveNonnegative : ∀ᵐ point ∂measure, 0 ≤ positive point :=
    hpositive.mono fun point hpoint => hpoint.symm ▸ le_max_right _ _
  have hconstantIntegrable : Integrable (fun point => bound * positive point) measure :=
    ((Lp.memLp positive).integrable (by norm_num)).const_mul bound
  have hsequence (number : ℕ) : inner ℝ (sequence number) positive ≤
      ∫ point, bound * positive point ∂measure := by
    rw [L2.real_inner_eq_integral]
    apply integral_mono_ae (L2.integrable_mul _ _) hconstantIntegrable
    filter_upwards [hbound number, hpositiveNonnegative] with point hpoint hnonnegative
    exact mul_le_mul_of_nonneg_right hpoint hnonnegative
  have hlimit : inner ℝ limit positive ≤ ∫ point, bound * positive point ∂measure :=
    le_of_tendsto' (hweak positive) hsequence
  have hidentity : (fun point => limit point * positive point - bound * positive point)
      =ᵐ[measure] fun point => positive point ^ 2 := by
    filter_upwards [hpositive] with point hpoint
    rw [hpoint]
    change limit point * max (limit point - bound) 0 - bound * max (limit point - bound) 0 =
      max (limit point - bound) 0 ^ 2
    by_cases hnonnegative : 0 ≤ limit point - bound
    · rw [max_eq_left hnonnegative]
      ring
    · rw [max_eq_right (le_of_not_ge hnonnegative)]
      ring
  have hsquare : (∫ point, positive point ^ 2 ∂measure) ≤ 0 := by
    rw [← integral_congr_ae hidentity, integral_sub (L2.integrable_mul _ _) hconstantIntegrable]
    rw [L2.real_inner_eq_integral] at hlimit
    linarith
  have hzero : (∫ point, positive point ^ 2 ∂measure) = 0 :=
    le_antisymm hsquare (integral_nonneg fun _ => sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun point => sq_nonneg (positive point))
    (Lp.memLp positive).integrable_sq).mp hzero
  filter_upwards [hpositive, hae] with point hpoint hzeroPoint
  have hpositiveZero : positive point = 0 := sq_eq_zero_iff.mp hzeroPoint
  have hmax : max (limit point - bound) 0 = 0 := hpoint.symm.trans hpositiveZero
  linarith [le_max_left (limit point - bound) 0]

theorem ae_abs_le_of_weak_L2_limit
    {X : Type*} [MeasurableSpace X] {measure : Measure X} [IsFiniteMeasure measure]
    (sequence : ℕ → Lp ℝ 2 measure) (limit : Lp ℝ 2 measure) (bound : ℝ)
    (hbound : ∀ number, ∀ᵐ point ∂measure, |sequence number point| ≤ bound)
    (hweak : ∀ test : Lp ℝ 2 measure,
      Tendsto (fun number => inner ℝ (sequence number) test) atTop (𝓝 (inner ℝ limit test))) :
    ∀ᵐ point ∂measure, |limit point| ≤ bound := by
  have hupper := ae_le_of_weak_L2_limit sequence limit bound
    (fun number => (hbound number).mono fun point hpoint => (le_abs_self _).trans hpoint) hweak
  have hlower := ae_le_of_weak_L2_limit (fun number => -sequence number) (-limit) bound (by
    intro number
    filter_upwards [hbound number, Lp.coeFn_neg (sequence number)] with point hpoint hnegative
    rw [hnegative, Pi.neg_apply]
    exact (neg_le_abs _).trans hpoint) (by
    intro test
    simpa only [inner_neg_left] using (hweak test).neg)
  filter_upwards [hupper, hlower, Lp.coeFn_neg limit] with point hupperPoint hlowerPoint hnegative
  rw [hnegative, Pi.neg_apply] at hlowerPoint
  exact abs_le.mpr ⟨by linarith, hupperPoint⟩

end

end JSPPenrose
