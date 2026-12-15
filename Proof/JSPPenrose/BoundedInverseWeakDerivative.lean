module

public import JSPPenrose.WeakRegularizedSourceH1
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
The reciprocal of a positive bounded weakly differentiable scalar has
its explicit weak derivative. The compact-range argument retains the
original function and its L2 derivative.
-/

@[expose] public section

namespace JSPPenrose.WeakRegularizedSource

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ENNReal

theorem weak_inverse_of_positive_range
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {measure : Measure E} [measure.IsAddHaarMeasure] {region : Opens E}
    {function : E → ℝ} {derivative : E → E →L[ℝ] ℝ}
    (hweak : EllipticPdes.HasWeakFDerivOn region function derivative measure)
    {lower upper : ℝ} (hlower : 0 < lower)
    (hrange : ∀ᵐ point ∂measure.restrict region, function point ∈ Icc lower upper)
    {exponent : ℝ≥0∞} (hderivative : MemLp derivative exponent (measure.restrict region)) :
    EllipticPdes.HasWeakFDerivOn region (fun point => (function point)⁻¹)
      (fun point => -((function point) ^ 2)⁻¹ • derivative point) measure ∧
      MemLp (fun point => -((function point) ^ 2)⁻¹ • derivative point)
        exponent (measure.restrict region) := by
  have hsmooth : ContDiffOn ℝ 1 (fun value : ℝ => value⁻¹) (Ioi 0) := by
    intro value hvalue
    exact (contDiffAt_inv ℝ (show value ≠ 0 from ne_of_gt hvalue)).contDiffWithinAt
  obtain ⟨bound, hchain⟩ := exists_compact_chain_rule_bound (E := E) (μ := measure) (Ω := region)
    isCompact_Icc isOpen_Ioi (fun value hvalue => hlower.trans_le hvalue.1) hsmooth
  obtain ⟨hcomposed, hnorm⟩ := hchain function derivative hweak hrange
  have hformula : (fun point => deriv (fun value : ℝ => value⁻¹) (function point) • derivative point)
      =ᵐ[measure.restrict region] fun point => -((function point) ^ 2)⁻¹ • derivative point := by
    filter_upwards [hrange] with point hpoint
    rw [(hasDerivAt_inv (hlower.trans_le hpoint.1).ne').deriv]
  exact ⟨hcomposed.congr_ae Filter.EventuallyEq.rfl hformula,
    ((hnorm exponent hderivative).1).ae_eq hformula⟩

end

end JSPPenrose.WeakRegularizedSource
