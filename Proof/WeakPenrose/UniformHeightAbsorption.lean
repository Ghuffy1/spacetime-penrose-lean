module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace JSPPenrose.ClosedFloorEstimates

open Filter MeasureTheory Set
open scoped BigOperators Topology

/-- A geometric loss on enlarging patches absorbs their individual
supremum bounds and leaves a constant depending only on the inhomogeneity. -/
theorem geometric_radius_absorption
    (supremum : ℕ → ℝ) {contraction growth amplitude upper : ℝ}
    (hcontraction : 0 ≤ contraction) (hcontractive : contraction < 1)
    (hgrowth : 0 ≤ growth) (hproduct : contraction * growth < 1)
    (hupper : ∀ index, supremum index ≤ upper)
    (hstep : ∀ index, supremum index ≤
      contraction * supremum (index + 1) + amplitude * growth ^ index) :
    supremum 0 ≤ amplitude / (1 - contraction * growth) := by
  have hiteration (index : ℕ) :
      supremum 0 ≤ contraction ^ index * supremum index +
        amplitude * ∑ earlier ∈ Finset.range index, (contraction * growth) ^ earlier := by
    induction index with
    | zero => simp
    | succ index ih =>
      calc
        _ ≤ contraction ^ index * supremum index +
              amplitude * ∑ earlier ∈ Finset.range index, (contraction * growth) ^ earlier := ih
        _ ≤ contraction ^ index *
              (contraction * supremum (index + 1) + amplitude * growth ^ index) +
              amplitude * ∑ earlier ∈ Finset.range index, (contraction * growth) ^ earlier :=
          add_le_add (mul_le_mul_of_nonneg_left (hstep index) (pow_nonneg hcontraction _)) le_rfl
        _ = _ := by rw [Finset.sum_range_succ, pow_succ contraction, mul_pow]; ring
  have hbounded (index : ℕ) :
      supremum 0 ≤ contraction ^ index * upper +
        amplitude * ∑ earlier ∈ Finset.range index, (contraction * growth) ^ earlier :=
    (hiteration index).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hupper index) (pow_nonneg hcontraction _)) le_rfl)
  have hzero : Tendsto (fun index : ℕ => contraction ^ index * upper) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hcontraction hcontractive).mul_const upper
  have hsum := (hasSum_geometric_of_lt_one (mul_nonneg hcontraction hgrowth) hproduct).tendsto_sum_nat
  have hlimit : Tendsto (fun index : ℕ => contraction ^ index * upper +
        amplitude * ∑ earlier ∈ Finset.range index, (contraction * growth) ^ earlier)
        atTop (𝓝 (amplitude / (1 - contraction * growth))) := by
    simpa only [zero_add, div_eq_mul_inv] using hzero.add (hsum.const_mul amplitude)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlimit (Eventually.of_forall hbounded)

/-- With radii enlarged in dyadic steps, the eleventh-power loss is
absorbed by the factor 2^{-12} from the interpolation estimate. -/
theorem dyadic_radius_absorption (supremum : ℕ → ℝ) (amplitude upper : ℝ)
    (hupper : ∀ index, supremum index ≤ upper)
    (hstep : ∀ index, supremum index ≤
      (1 / 4096 : ℝ) * supremum (index + 1) + amplitude * (2048 : ℝ) ^ index) :
    supremum 0 ≤ 2 * amplitude := by
  have h := geometric_radius_absorption supremum (contraction := (1 / 4096 : ℝ))
    (growth := 2048) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hupper hstep
  convert h using 1
  ring

/-- A continuous function on the closure of an open region inherits the
almost-everywhere bound under any measure dominating the base measure there. -/
theorem continuous_le_on_closure_of_ae_le
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {measure weighted : Measure X} [measure.IsOpenPosMeasure]
    {region : Set X} (hregion : IsOpen region) (hdominated : measure.restrict region ≤ weighted)
    {function : X → ℝ} {bound : ℝ} (hcontinuous : ContinuousOn function (closure region))
    (hbound : ∀ᵐ point ∂weighted, function point ≤ bound) :
    ∀ point ∈ closure region, function point ≤ bound := by
  have hbase : ∀ᵐ point ∂measure.restrict region, function point ≤ bound := ae_mono hdominated hbound
  have hmax : (fun point => max (function point) bound) =ᵐ[measure.restrict region]
      (fun _ => bound) := hbase.mono fun _ h => max_eq_right h
  have hcont : ContinuousOn (fun point => max (function point) bound) (closure region) :=
    hcontinuous.sup' continuousOn_const
  have heq : EqOn (fun point => max (function point) bound) (fun _ => bound) region :=
    Measure.eqOn_open_of_ae_eq hmax hregion (hcont.mono subset_closure) continuousOn_const
  have hclosure := heq.of_subset_closure hcont continuousOn_const subset_closure (Subset.rfl)
  exact fun point hp => (le_max_left (function point) bound).trans_eq (hclosure hp)

end JSPPenrose.ClosedFloorEstimates
