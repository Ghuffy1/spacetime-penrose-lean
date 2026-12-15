module

public import EllipticPdes.Sobolev.Graph
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Tactic.NormNum

/-! Transfer of a smooth trace estimate to the actual H01 completion by density and Fatou. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal
open EllipticPdes

theorem h01_trace_bound_of_smooth_bound
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (measure : Measure (EuclideanSpace ℝ (Fin dimension)))
    (habsolutelyContinuous : measure ≪ volume.restrict region)
    (gradientConstant valueConstant : ℝ)
    (hsmooth : ∀ test : testFunctions region,
      (∫⁻ point, ENNReal.ofReal ((test : EuclideanSpace ℝ (Fin dimension) → ℝ) point ^ (2 : ℕ)) ∂measure) ≤
        ENNReal.ofReal (gradientConstant *
            ‖H1Graph.gradL (H1Graph.testGraphₗ volume region test)‖ ^ (2 : ℕ) +
          valueConstant * ‖H1Graph.fnL (H1Graph.testGraphₗ volume region test)‖ ^ (2 : ℕ)))
    (function : H1Graph.H01 volume region) :
    (∫⁻ point, ENNReal.ofReal (H1Graph.fnL function.val point ^ (2 : ℕ)) ∂measure) ≤
      ENNReal.ofReal (gradientConstant * ‖H1Graph.gradL function.val‖ ^ (2 : ℕ) +
        valueConstant * ‖H1Graph.fnL function.val‖ ^ (2 : ℕ)) := by
  obtain ⟨sequence, hsequence⟩ := H1Graph.exists_seq_testGraphₗ_tendsto function.property
  obtain ⟨hvalues, hgradients⟩ := H1Graph.tendsto_iff.mp hsequence
  have hvaluesNorm : Tendsto
      (fun index => eLpNorm ((sequence index : EuclideanSpace ℝ (Fin dimension) → ℝ) -
        (H1Graph.fnL function.val : EuclideanSpace ℝ (Fin dimension) → ℝ)) 2 (volume.restrict region)) atTop (𝓝 0) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hvalues).congr fun index =>
      eLpNorm_congr_ae ((H1Graph.coeFn_fnL_testGraphₗ (sequence index)).sub EventuallyEq.rfl)
  obtain ⟨indices, hindices, hpointwise⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      hvaluesNorm).exists_seq_tendsto_ae
  have hpointwiseTrace : ∀ᵐ point ∂measure,
      Tendsto (fun index => ENNReal.ofReal ((sequence (indices index) : EuclideanSpace ℝ (Fin dimension) → ℝ) point ^ (2 : ℕ)))
        atTop (𝓝 (ENNReal.ofReal (H1Graph.fnL function.val point ^ (2 : ℕ)))) := by
    filter_upwards [habsolutelyContinuous.ae_le hpointwise] with point hpoint
    exact ENNReal.tendsto_ofReal (hpoint.pow 2)
  have hright : Tendsto
      (fun index => ENNReal.ofReal (gradientConstant *
          ‖H1Graph.gradL (H1Graph.testGraphₗ volume region (sequence (indices index)))‖ ^ (2 : ℕ) +
        valueConstant *
          ‖H1Graph.fnL (H1Graph.testGraphₗ volume region (sequence (indices index)))‖ ^ (2 : ℕ)))
      atTop (𝓝 (ENNReal.ofReal (gradientConstant * ‖H1Graph.gradL function.val‖ ^ (2 : ℕ) +
        valueConstant * ‖H1Graph.fnL function.val‖ ^ (2 : ℕ)))) :=
    ENNReal.tendsto_ofReal ((((hgradients.comp hindices.tendsto_atTop).norm.pow 2).const_mul
      gradientConstant).add (((hvalues.comp hindices.tendsto_atTop).norm.pow 2).const_mul valueConstant))
  calc
    _ = ∫⁻ point, liminf
        (fun index => ENNReal.ofReal ((sequence (indices index) : EuclideanSpace ℝ (Fin dimension) → ℝ) point ^ (2 : ℕ))) atTop ∂measure := by
      apply lintegral_congr_ae
      filter_upwards [hpointwiseTrace] with point hpoint
      exact hpoint.liminf_eq.symm
    _ ≤ liminf (fun index => ∫⁻ point,
        ENNReal.ofReal ((sequence (indices index) : EuclideanSpace ℝ (Fin dimension) → ℝ) point ^ (2 : ℕ)) ∂measure) atTop :=
      lintegral_liminf_le fun index =>
        ((sequence (indices index)).property.1.continuous.measurable.pow_const 2).ennreal_ofReal
    _ ≤ liminf (fun index => ENNReal.ofReal (gradientConstant *
          ‖H1Graph.gradL (H1Graph.testGraphₗ volume region (sequence (indices index)))‖ ^ (2 : ℕ) +
        valueConstant *
          ‖H1Graph.fnL (H1Graph.testGraphₗ volume region (sequence (indices index)))‖ ^ (2 : ℕ))) atTop :=
      Filter.liminf_le_liminf (Eventually.of_forall fun index => hsmooth (sequence (indices index)))
    _ = _ := hright.liminf_eq

end

end JSPPenrose
