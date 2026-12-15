module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Function.L2Space

/-!
The mean minimizes squared Hilbert-space deviation. The exact energy
decomposition supplies the mean-increment bound for nested-ball excess
iterations without differentiability assumptions.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.Campanato

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace

variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def deviationEnergy (measure : Measure X) (function : X → E) (reference : E) : ℝ :=
  ∫ point, ‖function point - reference‖ ^ 2 ∂measure

theorem deviation_energy_decomposition
    (measure : Measure X) [IsFiniteMeasure measure]
    (function : X → E) (hfunction : MemLp function 2 measure) (reference : E) :
    deviationEnergy measure function reference =
      deviationEnergy measure function (average measure function) +
        measure.real univ * ‖average measure function - reference‖ ^ 2 := by
  let mean := average measure function
  have hcentered : MemLp (fun point => function point - mean) 2 measure :=
    hfunction.sub (memLp_const mean)
  have hcenteredIntegral : Integrable (fun point => function point - mean) measure :=
    hcentered.integrable (by norm_num)
  have hcenteredSquare : Integrable (fun point => ‖function point - mean‖ ^ 2) measure :=
    (memLp_two_iff_integrable_sq_norm hcentered.aestronglyMeasurable).mp hcentered
  have hcross : Integrable (fun point => ⟪function point - mean, mean - reference⟫) measure :=
    hcenteredIntegral.inner_const _
  have hcrossZero : (∫ point, ⟪function point - mean, mean - reference⟫ ∂measure) = 0 := by
    have hswap : (fun point => ⟪function point - mean, mean - reference⟫) =
        fun point => ⟪mean - reference, function point - mean⟫ := by
      funext point
      exact real_inner_comm _ _
    rw [hswap, integral_inner hcenteredIntegral]
    change ⟪mean - reference, ∫ point, function point - average measure function ∂measure⟫ = 0
    rw [integral_sub_average, inner_zero_right]
  have hpointwise (point : X) :
      ‖function point - reference‖ ^ 2 = ‖function point - mean‖ ^ 2 +
        2 * ⟪function point - mean, mean - reference⟫ + ‖mean - reference‖ ^ 2 := by
    have hsum : function point - reference = (function point - mean) + (mean - reference) := by abel
    rw [hsum, norm_add_sq_real]
  have hconstant : Integrable (fun _ : X => ‖mean - reference‖ ^ 2) measure := integrable_const _
  unfold deviationEnergy
  rw [integral_congr_ae (Eventually.of_forall hpointwise)]
  calc
    _ = (∫ point, ‖function point - mean‖ ^ 2 +
          2 * ⟪function point - mean, mean - reference⟫ ∂measure) +
        ∫ point, ‖mean - reference‖ ^ 2 ∂measure :=
      integral_add (hcenteredSquare.add (hcross.const_mul 2)) hconstant
    _ = _ := by
      rw [integral_add hcenteredSquare (hcross.const_mul 2), integral_const_mul,
        hcrossZero, mul_zero, add_zero, integral_const, smul_eq_mul]

theorem mean_minimizes_deviation_energy
    (measure : Measure X) [IsFiniteMeasure measure]
    (function : X → E) (hfunction : MemLp function 2 measure) (reference : E) :
    deviationEnergy measure function (average measure function) ≤
      deviationEnergy measure function reference := by
  rw [deviation_energy_decomposition measure function hfunction reference]
  exact le_add_of_nonneg_right (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))

theorem mean_deviation_sq_le_energy
    (measure : Measure X) [IsFiniteMeasure measure]
    (function : X → E) (hfunction : MemLp function 2 measure) (reference : E) :
    measure.real univ * ‖average measure function - reference‖ ^ 2 ≤
      deviationEnergy measure function reference := by
  rw [deviation_energy_decomposition measure function hfunction reference]
  exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)

theorem mean_norm_sq_le_energy
    (measure : Measure X) [IsFiniteMeasure measure]
    (function : X → E) (hfunction : MemLp function 2 measure) :
    measure.real univ * ‖average measure function‖ ^ 2 ≤
      ∫ point, ‖function point‖ ^ 2 ∂measure := by
  simpa only [sub_zero, deviationEnergy] using
    mean_deviation_sq_le_energy measure function hfunction 0

theorem nested_mean_increment_sq_le_energy
    (measure : Measure X) {inner outer : Set X} (hsubset : inner ⊆ outer)
    [IsFiniteMeasure (measure.restrict inner)] [IsFiniteMeasure (measure.restrict outer)]
    (function : X → E) (hfunction : MemLp function 2 (measure.restrict outer)) :
    (measure.restrict inner).real univ *
      ‖average (measure.restrict inner) function - average (measure.restrict outer) function‖ ^ 2 ≤
      deviationEnergy (measure.restrict outer) function
        (average (measure.restrict outer) function) := by
  have hinner : MemLp function 2 (measure.restrict inner) :=
    hfunction.mono_measure (Measure.restrict_mono hsubset le_rfl)
  have hfirst := mean_deviation_sq_le_energy (measure.restrict inner) function hinner
    (average (measure.restrict outer) function)
  have hcentered : MemLp
      (fun point => function point - average (measure.restrict outer) function)
      2 (measure.restrict outer) := hfunction.sub (memLp_const _)
  have hintegrable := (memLp_two_iff_integrable_sq_norm hcentered.aestronglyMeasurable).mp hcentered
  have hcomparison : deviationEnergy (measure.restrict inner) function
      (average (measure.restrict outer) function) ≤
      deviationEnergy (measure.restrict outer) function (average (measure.restrict outer) function) :=
    setIntegral_mono_set hintegrable (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ hpoint => hsubset hpoint)
  exact hfirst.trans hcomparison

end

end JSPPenrose.Campanato
