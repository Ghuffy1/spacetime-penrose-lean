module

public import JSPPenrose.L2ExcessComparison

/-!
The excess estimate transfers from a harmonic comparison to the
original weak gradient through its actual L2 correction. Only the
comparison region needs an almost-everywhere representative identity.
-/

@[expose] public section

namespace JSPPenrose.Campanato

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace

variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem weak_comparison_excess_step
    (measure : Measure X) {inner comparison outer : Set X}
    (hinner : inner ⊆ comparison) (hcomparison : comparison ⊆ outer)
    [IsFiniteMeasure (measure.restrict inner)] [IsFiniteMeasure (measure.restrict comparison)]
    [IsFiniteMeasure (measure.restrict outer)]
    (function harmonic correction : X → E)
    (hfunction : MemLp function 2 (measure.restrict outer))
    (hcorrection : MemLp correction 2 (measure.restrict outer))
    (hdecomposition : function =ᵐ[measure.restrict comparison]
      fun point => harmonic point + correction point)
    (reference improved : E) (factor : ℝ) (hfactor : 0 ≤ factor)
    (hestimate : deviationEnergy (measure.restrict inner) harmonic improved ≤
      factor * deviationEnergy (measure.restrict comparison) harmonic reference) :
    deviationEnergy (measure.restrict inner) function improved ≤
      4 * factor * deviationEnergy (measure.restrict outer) function reference +
        (4 * factor + 2) * (∫ point in outer, ‖correction point‖ ^ 2 ∂measure) := by
  have hfunctionComparison := hfunction.mono_measure (Measure.restrict_mono hcomparison le_rfl)
  have hcorrectionComparison := hcorrection.mono_measure (Measure.restrict_mono hcomparison le_rfl)
  have hharmonicEq : (fun point => function point - correction point)
      =ᵐ[measure.restrict comparison] harmonic := by
    filter_upwards [hdecomposition] with point hpoint
    rw [hpoint]
    abel
  have hharmonic := (hfunctionComparison.sub hcorrectionComparison).ae_eq hharmonicEq
  have hfunctionInner := hfunctionComparison.mono_measure (Measure.restrict_mono hinner le_rfl)
  have hcorrectionInner := hcorrectionComparison.mono_measure (Measure.restrict_mono hinner le_rfl)
  have hharmonicInner := hharmonic.mono_measure (Measure.restrict_mono hinner le_rfl)
  have hdecompositionInner := ae_restrict_of_ae_restrict_of_subset hinner hdecomposition
  have horiginal := deviation_energy_comparison (measure.restrict inner)
    function harmonic correction hfunctionInner hharmonicInner hcorrectionInner hdecompositionInner improved
  have hharmonicDecomposition : harmonic =ᵐ[measure.restrict comparison]
      fun point => function point - correction point := hharmonicEq.symm
  have hreverse := deviation_energy_after_subtraction (measure.restrict comparison)
    function harmonic correction hfunctionComparison hharmonic hcorrectionComparison
    hharmonicDecomposition reference
  have hfunctionEnergy : Integrable (fun point => ‖function point - reference‖ ^ 2)
      (measure.restrict outer) :=
    (memLp_two_iff_integrable_sq_norm (hfunction.sub (memLp_const reference)).aestronglyMeasurable).mp
      (hfunction.sub (memLp_const reference))
  have hcorrectionEnergy : Integrable (fun point => ‖correction point‖ ^ 2)
      (measure.restrict outer) :=
    (memLp_two_iff_integrable_sq_norm hcorrection.aestronglyMeasurable).mp hcorrection
  have hfunctionRestriction : deviationEnergy (measure.restrict comparison) function reference ≤
      deviationEnergy (measure.restrict outer) function reference :=
    setIntegral_mono_set hfunctionEnergy (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ hx => hcomparison hx)
  have hcorrectionRestriction : (∫ point in comparison, ‖correction point‖ ^ 2 ∂measure) ≤
      ∫ point in outer, ‖correction point‖ ^ 2 ∂measure :=
    setIntegral_mono_set hcorrectionEnergy (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ hx => hcomparison hx)
  have hcorrectionInnerRestriction : (∫ point in inner, ‖correction point‖ ^ 2 ∂measure) ≤
      ∫ point in outer, ‖correction point‖ ^ 2 ∂measure :=
    setIntegral_mono_set hcorrectionEnergy (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ hx => hcomparison (hinner hx))
  have hcomparisonBound := hreverse.trans
    (add_le_add (mul_le_mul_of_nonneg_left hfunctionRestriction (by norm_num))
      (mul_le_mul_of_nonneg_left hcorrectionRestriction (by norm_num)))
  have hscaled := mul_le_mul_of_nonneg_left (hestimate.trans
    (mul_le_mul_of_nonneg_left hcomparisonBound hfactor)) (by norm_num : (0 : ℝ) ≤ 2)
  linarith

end

end JSPPenrose.Campanato
