module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Sequences

/-!
A bounded continuous spatial nonlinearity gives a continuous L2 source
on a finite measure space, without a global derivative bound.
-/

@[expose] public section

namespace JSPPenrose.BoundedL2Superposition

noncomputable section

open Filter MeasureTheory
open scoped Topology NNReal ENNReal RealInnerProductSpace

variable {X V : Type*} [NormedAddCommGroup X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {measure : Measure X} [IsFiniteMeasure measure]

def lift (source : X → V → ℝ)
    (hcontinuous : Continuous (fun pair : X × V => source pair.1 pair.2))
    (bound : ℝ) (hbound : ∀ point vector, |source point vector| ≤ bound)
    (field : Lp V 2 measure) : Lp ℝ 2 measure :=
  (MemLp.of_bound (hcontinuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_id.prodMk (Lp.aestronglyMeasurable field))) bound
      (Eventually.of_forall fun point => by simpa only [Real.norm_eq_abs, id_eq] using hbound point (field point))).toLp
        (fun point => source point (field point))

theorem lift_ae (source : X → V → ℝ)
    (hcontinuous : Continuous (fun pair : X × V => source pair.1 pair.2))
    (bound : ℝ) (hbound : ∀ point vector, |source point vector| ≤ bound)
    (field : Lp V 2 measure) :
    (lift source hcontinuous bound hbound field : X → ℝ) =ᵐ[measure]
      fun point => source point (field point) := MemLp.coeFn_toLp _

theorem exists_lift_norm_bound (source : X → V → ℝ)
    (hcontinuous : Continuous (fun pair : X × V => source pair.1 pair.2))
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ point vector, |source point vector| ≤ bound) :
    ∃ normBound ≥ (0 : ℝ), ∀ field : Lp V 2 measure,
      ‖lift source hcontinuous bound hbound field‖ ≤ normBound := by
  let majorant : Lp ℝ 2 measure := (memLp_const bound).toLp (fun _ : X => bound)
  refine ⟨‖majorant‖, norm_nonneg _, fun field => ?_⟩
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [lift_ae source hcontinuous bound hbound field,
    (memLp_const bound).coeFn_toLp] with point hsource hmajorant
  rw [hsource, Real.norm_eq_abs, Real.norm_eq_abs]
  change |source point (field point)| ≤ |majorant point|
  rw [hmajorant, abs_of_nonneg hboundNonnegative]
  exact hbound point (field point)

theorem lift_continuous (source : X → V → ℝ)
    (hcontinuous : Continuous (fun pair : X × V => source pair.1 pair.2))
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ point vector, |source point vector| ≤ bound) :
    Continuous (lift (measure := measure) source hcontinuous bound hbound) := by
  apply continuous_iff_seqContinuous.mpr
  intro fields field hfields
  apply Filter.tendsto_of_subseq_tendsto
  intro subsequence hsubsequence
  have hmeasure := tendstoInMeasure_of_tendsto_Lp (hfields.comp hsubsequence)
  obtain ⟨indices, hindices, hae⟩ := hmeasure.exists_seq_tendsto_ae
  refine ⟨indices, ?_⟩
  let differences := fun number => lift source hcontinuous bound hbound (fields (subsequence (indices number))) -
    lift source hcontinuous bound hbound field
  have hrepresentatives : ∀ᵐ point ∂measure, ∀ number,
      differences number point = source point (fields (subsequence (indices number)) point) -
        source point (field point) := by
    apply ae_all_iff.mpr
    intro number
    filter_upwards [lift_ae source hcontinuous bound hbound (fields (subsequence (indices number))),
      lift_ae source hcontinuous bound hbound field,
      Lp.coeFn_sub (lift source hcontinuous bound hbound (fields (subsequence (indices number))))
        (lift source hcontinuous bound hbound field)] with point hleft hright hsub
    exact hsub.trans (congrArg₂ (fun first second : ℝ => first - second) hleft hright)
  have hpointwise : ∀ᵐ point ∂measure, Tendsto (fun number => differences number point) atTop (𝓝 0) := by
    filter_upwards [hae, hrepresentatives] with point hlimit hrepr
    have hsource : Tendsto
        (fun number => source point (fields (subsequence (indices number)) point))
        atTop (𝓝 (source point (field point))) := by
      have hcomposition := (hcontinuous.tendsto (point, field point)).comp
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => point) atTop (𝓝 point)).prodMk_nhds hlimit)
      exact hcomposition.congr (fun _ => rfl)
    have hdifference := hsource.sub_const (source point (field point))
    simpa only [Function.comp_apply, sub_self, hrepr] using hdifference
  have hdominated (number : ℕ) : ∀ᵐ point ∂measure,
      ‖(differences number point) ^ 2‖ ≤ (2 * bound) ^ 2 := by
    filter_upwards [hrepresentatives] with point hrepr
    have habsolute : |differences number point| ≤ 2 * bound := by
      rw [hrepr number]
      have hleftBound := hbound point (fields (subsequence (indices number)) point)
      have hrightBound := hbound point (field point)
      exact (abs_sub _ _).trans (by linarith only [hleftBound, hrightBound])
    have hsquare := pow_le_pow_left₀ (abs_nonneg _) habsolute 2
    simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using hsquare
  have hintegral := tendsto_integral_of_dominated_convergence
    (F := fun number point => differences number point ^ 2) (f := fun _ : X => (0 : ℝ))
    (fun _ : X => (2 * bound) ^ 2)
    (fun number => (continuous_id.pow 2 : Continuous (fun value : ℝ => value ^ 2)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (differences number)))
    (integrable_const _) hdominated (hpointwise.mono fun point hlimit => by
      simpa only [zero_pow two_ne_zero] using hlimit.pow 2)
  have hnormSquare (number : ℕ) :
      ∫ point, differences number point ^ 2 ∂measure = ‖differences number‖ ^ 2 := by
    calc
      _ = inner ℝ (differences number) (differences number) := by
        rw [L2.inner_def]
        simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      _ = _ := real_inner_self_eq_norm_sq _
  have hsquares : Tendsto (fun number => ‖differences number‖ ^ 2) atTop (𝓝 0) := by
    simpa only [hnormSquare, integral_zero] using hintegral
  have hnorms := hsquares.sqrt
  have hnormLimit : Tendsto (fun number => ‖differences number‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hnorms
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnormLimit

end

end JSPPenrose.BoundedL2Superposition
