module

public import JSPPenrose.WeightedH01Trace
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Positive-power trace bounds pass from test graphs to the H01 completion. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set EllipticPdes
open scoped Topology ENNReal

theorem smooth_power_trace_bound_of_normalized_bound
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (measure : Measure (EuclideanSpace ℝ (Fin dimension)))
    (habsolutelyContinuous : measure ≪ volume.restrict region)
    (constant power : ℝ) (hconstant : 0 ≤ constant) (hpower : 0 < power)
    (hnormalized : ∀ test : testFunctions region,
      ‖H1Graph.testGraphₗ volume region test‖ ≤ 1 →
      (∫⁻ point, ENNReal.ofReal (‖(test : EuclideanSpace ℝ (Fin dimension) → ℝ) point‖ ^ power) ∂measure) ≤ ENNReal.ofReal constant)
    (test : testFunctions region) :
    (∫⁻ point, ENNReal.ofReal (‖(test : EuclideanSpace ℝ (Fin dimension) → ℝ) point‖ ^ power) ∂measure) ≤
      ENNReal.ofReal (constant * ‖H1Graph.testGraphₗ volume region test‖ ^ power) := by
  let graph := H1Graph.testGraphₗ volume region test
  by_cases hzero : graph = 0
  · have hvalue : (test : EuclideanSpace ℝ (Fin dimension) → ℝ) =ᵐ[measure] 0 := by
      apply habsolutelyContinuous.ae_le
      have hvalueGraph := H1Graph.coeFn_fnL_testGraphₗ (μ:=volume) test
      have hgraphZero : H1Graph.fnL (H1Graph.testGraphₗ volume region test) = 0 := by
        simpa only [graph, H1Graph.fnL_zero] using congrArg H1Graph.fnL hzero
      rw [hgraphZero] at hvalueGraph
      exact hvalueGraph.symm.trans (Lp.coeFn_zero ℝ 2 (volume.restrict region))
    have hleft : (∫⁻ point, ENNReal.ofReal (‖(test : EuclideanSpace ℝ (Fin dimension) → ℝ) point‖ ^ power) ∂measure) = 0 := by
      apply (lintegral_eq_zero_iff
        (test.property.1.continuous.measurable.norm.pow_const power).ennreal_ofReal).mpr
      filter_upwards [hvalue] with point hpoint
      simp only [hpoint, Pi.zero_apply, norm_zero, Real.zero_rpow hpower.ne', ENNReal.ofReal_zero]
    rw [hleft]
    exact zero_le
  have hnorm : 0 < ‖graph‖ := norm_pos_iff.mpr hzero
  let scalar := ‖graph‖⁻¹
  have hscalar : 0 < scalar := inv_pos.mpr hnorm
  have hscaled : ‖H1Graph.testGraphₗ volume region (scalar • test)‖ ≤ 1 := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hscalar]
    change scalar * ‖graph‖ ≤ 1
    exact (inv_mul_cancel₀ hnorm.ne').le
  have h := hnormalized (scalar • test) hscaled
  have hscaleIntegral :
      (∫⁻ point, ENNReal.ofReal (‖(↑(scalar • test) : EuclideanSpace ℝ (Fin dimension) → ℝ) point‖ ^ power) ∂measure) =
      ENNReal.ofReal (scalar ^ power) *
        ∫⁻ point, ENNReal.ofReal (‖(test : EuclideanSpace ℝ (Fin dimension) → ℝ) point‖ ^ power) ∂measure := by
    simp_rw [Submodule.coe_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hscalar.le,
      Real.mul_rpow hscalar.le (norm_nonneg _),
      ENNReal.ofReal_mul (Real.rpow_nonneg hscalar.le _)]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [hscaleIntegral] at h
  have hmultiplied := mul_le_mul_right h (ENNReal.ofReal (‖graph‖ ^ power))
  have hcancel : ‖graph‖ ^ power * scalar ^ power = 1 := by
    rw [← Real.mul_rpow hnorm.le hscalar.le]
    dsimp only [scalar]
    rw [mul_inv_cancel₀ hnorm.ne', Real.one_rpow]
  calc
    _ = ENNReal.ofReal (‖graph‖ ^ power) * (ENNReal.ofReal (scalar ^ power) *
        ∫⁻ point, ENNReal.ofReal (‖(test : EuclideanSpace ℝ (Fin dimension) → ℝ) point‖ ^ power) ∂measure) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hnorm.le _),
        hcancel, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (‖graph‖ ^ power) * ENNReal.ofReal constant := hmultiplied
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hnorm.le _), mul_comm]

theorem h01_power_trace_bound_of_smooth_bound
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (measure : Measure (EuclideanSpace ℝ (Fin dimension)))
    (habsolutelyContinuous : measure ≪ volume.restrict region)
    (constant power : ℝ) (hpower : 0 < power)
    (hsmooth : ∀ test : testFunctions region,
      (∫⁻ point, ENNReal.ofReal (‖(test : EuclideanSpace ℝ (Fin dimension) → ℝ) point‖ ^ power) ∂measure) ≤
        ENNReal.ofReal (constant * ‖H1Graph.testGraphₗ volume region test‖ ^ power))
    (function : H1Graph.H01 volume region) :
    (∫⁻ point, ENNReal.ofReal (‖H1Graph.fnL function.val point‖ ^ power) ∂measure) ≤
      ENNReal.ofReal (constant * ‖function.val‖ ^ power) := by
  obtain ⟨sequence, hsequence⟩ := H1Graph.exists_seq_testGraphₗ_tendsto function.property
  have hvalues := (H1Graph.tendsto_iff.mp hsequence).1
  have hvaluesNorm : Tendsto
      (fun index => eLpNorm ((sequence index : EuclideanSpace ℝ (Fin dimension) → ℝ) -
        (H1Graph.fnL function.val : EuclideanSpace ℝ (Fin dimension) → ℝ)) 2 (volume.restrict region)) atTop (𝓝 0) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hvalues).congr fun index =>
      eLpNorm_congr_ae ((H1Graph.coeFn_fnL_testGraphₗ (sequence index)).sub EventuallyEq.rfl)
  obtain ⟨indices, hindices, hpointwise⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      hvaluesNorm).exists_seq_tendsto_ae
  have hpointwiseTrace : ∀ᵐ point ∂measure,
      Tendsto (fun index => ENNReal.ofReal (‖(sequence (indices index) : EuclideanSpace ℝ (Fin dimension) → ℝ) point‖ ^ power))
        atTop (𝓝 (ENNReal.ofReal (‖H1Graph.fnL function.val point‖ ^ power))) := by
    filter_upwards [habsolutelyContinuous.ae_le hpointwise] with point hpoint
    exact ENNReal.tendsto_ofReal (hpoint.norm.rpow_const (Or.inr hpower.le))
  have hright : Tendsto
      (fun index => ENNReal.ofReal (constant *
        ‖H1Graph.testGraphₗ volume region (sequence (indices index))‖ ^ power))
      atTop (𝓝 (ENNReal.ofReal (constant * ‖function.val‖ ^ power))) :=
    ENNReal.tendsto_ofReal
      (((hsequence.comp hindices.tendsto_atTop).norm.rpow_const (Or.inr hpower.le)).const_mul constant)
  calc
    _ = ∫⁻ point, liminf
        (fun index => ENNReal.ofReal (‖(sequence (indices index) : EuclideanSpace ℝ (Fin dimension) → ℝ) point‖ ^ power)) atTop ∂measure := by
      apply lintegral_congr_ae
      filter_upwards [hpointwiseTrace] with point hpoint
      exact hpoint.liminf_eq.symm
    _ ≤ liminf (fun index => ∫⁻ point,
        ENNReal.ofReal (‖(sequence (indices index) : EuclideanSpace ℝ (Fin dimension) → ℝ) point‖ ^ power) ∂measure) atTop :=
      lintegral_liminf_le fun index =>
        (((sequence (indices index)).property.1.continuous.measurable.norm).pow_const power).ennreal_ofReal
    _ ≤ liminf (fun index => ENNReal.ofReal (constant *
        ‖H1Graph.testGraphₗ volume region (sequence (indices index))‖ ^ power)) atTop :=
      Filter.liminf_le_liminf (Eventually.of_forall fun index => hsmooth (sequence (indices index)))
    _ = _ := hright.liminf_eq

end

end JSPPenrose
