module

public import JSPPenrose.HilbertMeanEnergy
public import JSPPenrose.AffineBallIntegrals

/-!
The mean and RMS excess identities for arbitrary L2 vector fields.
These normalization and nested-mean estimates use no classical Hessian.
-/

@[expose] public section

namespace JSPPenrose.Campanato

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology RealInnerProductSpace

variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def rmsDeviation (measure : Measure X) (function : X → E) : ℝ :=
  Real.sqrt (deviationEnergy measure function (average measure function) / measure.real univ)

theorem rmsDeviation_nonnegative (measure : Measure X) (function : X → E) :
    0 ≤ rmsDeviation measure function := Real.sqrt_nonneg _

theorem rmsDeviation_square (measure : Measure X) (function : X → E) :
    rmsDeviation measure function ^ 2 =
      deviationEnergy measure function (average measure function) / measure.real univ :=
  Real.sq_sqrt (div_nonneg (integral_nonneg fun _ => sq_nonneg _) ENNReal.toReal_nonneg)

theorem rmsDeviation_square_mul_measure
    (measure : Measure X) (function : X → E) (hmeasure : 0 < measure.real univ) :
    rmsDeviation measure function ^ 2 * measure.real univ =
      deviationEnergy measure function (average measure function) := by
  rw [rmsDeviation_square, div_mul_cancel₀ _ hmeasure.ne']

theorem normalized_energy_decomposition
    (measure : Measure X) [IsFiniteMeasure measure]
    (function : X → E) (hfunction : MemLp function 2 measure) (hmeasure : 0 < measure.real univ) :
    (∫ point, ‖function point‖ ^ 2 ∂measure) / measure.real univ =
      rmsDeviation measure function ^ 2 + ‖average measure function‖ ^ 2 := by
  have h := deviation_energy_decomposition measure function hfunction 0
  simp only [deviationEnergy, sub_zero] at h
  rw [h, add_div, rmsDeviation_square]
  simp only [deviationEnergy, mul_div_cancel_left₀ _ hmeasure.ne']

theorem nested_mean_increment_of_measure_ratio
    (measure : Measure X) {inner outer : Set X} (hsubset : inner ⊆ outer)
    [IsFiniteMeasure (measure.restrict inner)] [IsFiniteMeasure (measure.restrict outer)]
    (function : X → E) (hfunction : MemLp function 2 (measure.restrict outer))
    (hinner : 0 < (measure.restrict inner).real univ)
    (houter : 0 < (measure.restrict outer).real univ)
    (factor : ℝ) (hfactor : 0 ≤ factor)
    (hratio : (measure.restrict outer).real univ = factor ^ 2 * (measure.restrict inner).real univ) :
    ‖average (measure.restrict inner) function - average (measure.restrict outer) function‖ ≤
      factor * rmsDeviation (measure.restrict outer) function := by
  have hincrement := nested_mean_increment_sq_le_energy measure hsubset function hfunction
  have hexcess := rmsDeviation_square_mul_measure (measure.restrict outer) function houter
  have hsquare : ‖average (measure.restrict inner) function - average (measure.restrict outer) function‖ ^ 2 ≤
      (factor * rmsDeviation (measure.restrict outer) function) ^ 2 := by
    apply (mul_le_mul_iff_right₀ hinner).mp
    rw [mul_pow]
    calc
      _ ≤ deviationEnergy (measure.restrict outer) function (average (measure.restrict outer) function) := hincrement
      _ = rmsDeviation (measure.restrict outer) function ^ 2 * (measure.restrict outer).real univ := hexcess.symm
      _ = _ := by rw [hratio]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hfactor (rmsDeviation_nonnegative _ _))).mp hsquare

end

end JSPPenrose.Campanato
