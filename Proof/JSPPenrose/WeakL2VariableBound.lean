module

public import JSPPenrose.WeakL2OrderLimit

/-!
Moving scalar bounds pass through weak L2 limits when their endpoints
converge. Subtracting the endpoint error reduces this to the established
fixed-bound weak order theorem.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace

theorem ae_le_of_weak_L2_limit_variable_bound
    {X : Type*} [MeasurableSpace X] {measure : Measure X} [IsFiniteMeasure measure]
    (sequence : ℕ → Lp ℝ 2 measure) (limit : Lp ℝ 2 measure)
    (bounds : ℕ → ℝ) (bound : ℝ) (hboundLimit : Tendsto bounds atTop (𝓝 bound))
    (hbound : ∀ number, ∀ᵐ point ∂measure, sequence number point ≤ bounds number)
    (hweak : ∀ test : Lp ℝ 2 measure,
      Tendsto (fun number => inner ℝ (sequence number) test) atTop (𝓝 (inner ℝ limit test))) :
    ∀ᵐ point ∂measure, limit point ≤ bound := by
  let one : Lp ℝ 2 measure := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
  have hone : one =ᵐ[measure] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  let adjusted : ℕ → Lp ℝ 2 measure := fun number =>
    sequence number - (bounds number - bound) • one
  have hadjusted (number : ℕ) : ∀ᵐ point ∂measure, adjusted number point ≤ bound := by
    filter_upwards [hbound number, hone,
      Lp.coeFn_sub (sequence number) ((bounds number - bound) • one),
      Lp.coeFn_smul (bounds number - bound) one] with point hpoint honeAt hsub hsmul
    change (sequence number - (bounds number - bound) • one) point ≤ bound
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, honeAt, mul_one]
    linarith
  apply ae_le_of_weak_L2_limit adjusted limit bound hadjusted
  intro test
  have hcorrection : Tendsto (fun number =>
      (bounds number - bound) * inner ℝ one test) atTop (𝓝 0) := by
    simpa only [sub_self, zero_mul] using
      ((hboundLimit.sub (tendsto_const_nhds (x := bound))).mul_const (inner ℝ one test))
  simpa only [adjusted, inner_sub_left, real_inner_smul_left, sub_zero] using
    (hweak test).sub hcorrection

theorem ae_interval_of_weak_L2_limit_variable_bounds
    {X : Type*} [MeasurableSpace X] {measure : Measure X} [IsFiniteMeasure measure]
    (sequence : ℕ → Lp ℝ 2 measure) (limit : Lp ℝ 2 measure)
    (lower upper : ℕ → ℝ) (lowerLimit upperLimit : ℝ)
    (hlowerLimit : Tendsto lower atTop (𝓝 lowerLimit))
    (hupperLimit : Tendsto upper atTop (𝓝 upperLimit))
    (hbound : ∀ number, ∀ᵐ point ∂measure,
      lower number ≤ sequence number point ∧ sequence number point ≤ upper number)
    (hweak : ∀ test : Lp ℝ 2 measure,
      Tendsto (fun number => inner ℝ (sequence number) test) atTop (𝓝 (inner ℝ limit test))) :
    ∀ᵐ point ∂measure, lowerLimit ≤ limit point ∧ limit point ≤ upperLimit := by
  have hupper := ae_le_of_weak_L2_limit_variable_bound sequence limit upper upperLimit hupperLimit
    (fun number => (hbound number).mono fun _ h => h.2) hweak
  have hlower := ae_le_of_weak_L2_limit_variable_bound (fun number => -sequence number) (-limit)
    (fun number => -lower number) (-lowerLimit) hlowerLimit.neg (by
      intro number
      filter_upwards [hbound number, Lp.coeFn_neg (sequence number)] with point hpoint hnegative
      rw [hnegative, Pi.neg_apply]
      exact neg_le_neg hpoint.1) (by
      intro test
      simpa only [inner_neg_left] using (hweak test).neg)
  filter_upwards [hupper, hlower, Lp.coeFn_neg limit] with point hupperAt hlowerAt hnegative
  rw [hnegative, Pi.neg_apply] at hlowerAt
  exact ⟨by linarith, hupperAt⟩

end

end JSPPenrose
