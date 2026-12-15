module

public import JSPPenrose.HilbertMeanEnergy

/-!
Squared excesses of arbitrary L2 fields admit the comparison estimates
needed for weak Campanato arguments. They require an almost-everywhere
decomposition, with no pointwise smoothness assumption.
-/

@[expose] public section

namespace JSPPenrose.Campanato

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace

variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem deviation_energy_comparison
    (measure : Measure X) [IsFiniteMeasure measure]
    (function harmonic correction : X → E)
    (hfunction : MemLp function 2 measure) (hharmonic : MemLp harmonic 2 measure)
    (hcorrection : MemLp correction 2 measure)
    (hdecomposition : function =ᵐ[measure] fun point => harmonic point + correction point)
    (reference : E) :
    deviationEnergy measure function reference ≤
      2 * deviationEnergy measure harmonic reference + 2 * (∫ point, ‖correction point‖ ^ 2 ∂measure) := by
  have hleft : Integrable (fun point => ‖function point - reference‖ ^ 2) measure :=
    (memLp_two_iff_integrable_sq_norm (hfunction.sub (memLp_const reference)).aestronglyMeasurable).mp
      (hfunction.sub (memLp_const reference))
  have hmiddle : Integrable (fun point => ‖harmonic point - reference‖ ^ 2) measure :=
    (memLp_two_iff_integrable_sq_norm (hharmonic.sub (memLp_const reference)).aestronglyMeasurable).mp
      (hharmonic.sub (memLp_const reference))
  have hright : Integrable (fun point => ‖correction point‖ ^ 2) measure :=
    (memLp_two_iff_integrable_sq_norm hcorrection.aestronglyMeasurable).mp hcorrection
  have hpoint : ∀ᵐ point ∂measure, ‖function point - reference‖ ^ 2 ≤
      2 * ‖harmonic point - reference‖ ^ 2 + 2 * ‖correction point‖ ^ 2 := by
    filter_upwards [hdecomposition] with point hpoint
    have htriangle : ‖function point - reference‖ ≤ ‖harmonic point - reference‖ + ‖correction point‖ := by
      rw [hpoint, show harmonic point + correction point - reference =
        (harmonic point - reference) + correction point by abel]
      exact norm_add_le _ _
    have hsquare := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htriangle
    nlinarith [sq_nonneg (‖harmonic point - reference‖ - ‖correction point‖)]
  have hbound := integral_mono_ae hleft ((hmiddle.const_mul 2).add (hright.const_mul 2)) hpoint
  simp only [Pi.add_apply] at hbound
  rw [integral_add (hmiddle.const_mul 2) (hright.const_mul 2)] at hbound
  simpa only [deviationEnergy, integral_const_mul] using hbound

theorem deviation_energy_after_subtraction
    (measure : Measure X) [IsFiniteMeasure measure]
    (function harmonic correction : X → E)
    (hfunction : MemLp function 2 measure) (hharmonic : MemLp harmonic 2 measure)
    (hcorrection : MemLp correction 2 measure)
    (hdecomposition : harmonic =ᵐ[measure] fun point => function point - correction point)
    (reference : E) :
    deviationEnergy measure harmonic reference ≤
      2 * deviationEnergy measure function reference + 2 * (∫ point, ‖correction point‖ ^ 2 ∂measure) := by
  have hdecomposition' : harmonic =ᵐ[measure] fun point => function point + -correction point := by
    filter_upwards [hdecomposition] with point hpoint
    simpa only [sub_eq_add_neg] using hpoint
  simpa only [norm_neg] using deviation_energy_comparison measure harmonic function
    (fun point => -correction point) hharmonic hfunction hcorrection.neg hdecomposition' reference

end

end JSPPenrose.Campanato
