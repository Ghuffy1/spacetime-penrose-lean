module

public import JSPPenrose.MorreyH01Trace
public import JSPPenrose.MeasurableDirichletForm
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-! An actual L1 source density defines a continuous H01 functional through the Morrey trace bound. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose.WeightedH01Source

noncomputable section

open Filter MeasureTheory Set EllipticPdes
open scoped Topology ENNReal RealInnerProductSpace

variable {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}

private theorem norm_sq_l2 {X : Type*} [MeasurableSpace X] {measure : Measure X}
    (function : Lp ℝ 2 measure) :
    ‖function‖ ^ (2 : ℕ) = ∫ point, function point ^ (2 : ℕ) ∂measure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem memLp_of_trace_bound
    (measure : Measure (EuclideanSpace ℝ (Fin dimension)))
    (habsolutelyContinuous : measure ≪ volume.restrict region)
    (constant : ℝ) (hconstant : 0 ≤ constant)
    (htrace : ∀ function : H1Graph.H01 volume region,
      (∫⁻ point, ENNReal.ofReal (H1Graph.fnL function.val point ^ (2 : ℕ)) ∂measure) ≤
        ENNReal.ofReal (constant * ‖function.val‖ ^ (2 : ℕ)))
    (function : H1Graph.H01 volume region) :
    MemLp (fun point => H1Graph.fnL function.val point) 2 measure := by
  have hmeasurable := (Lp.aestronglyMeasurable (H1Graph.fnL function.val)).mono_ac habsolutelyContinuous
  apply (memLp_two_iff_integrable_sq hmeasurable).mpr
  refine ⟨?_, ?_⟩
  · exact (continuous_pow 2).comp_aestronglyMeasurable hmeasurable
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun point => sq_nonneg _)).mpr
  exact (htrace function).trans_lt ENNReal.ofReal_lt_top

def valueMap
    (measure : Measure (EuclideanSpace ℝ (Fin dimension)))
    (habsolutelyContinuous : measure ≪ volume.restrict region)
    (constant : ℝ) (hconstant : 0 ≤ constant)
    (htrace : ∀ function : H1Graph.H01 volume region,
      (∫⁻ point, ENNReal.ofReal (H1Graph.fnL function.val point ^ (2 : ℕ)) ∂measure) ≤
        ENNReal.ofReal (constant * ‖function.val‖ ^ (2 : ℕ))) :
    H1Graph.H01 volume region →L[ℝ] Lp ℝ 2 measure :=
  LinearMap.mkContinuous
    { toFun := fun function =>
        (memLp_of_trace_bound measure habsolutelyContinuous constant hconstant htrace function).toLp
          (fun point => H1Graph.fnL function.val point)
      map_add' := by
        intro first second
        apply Lp.ext
        filter_upwards
          [(memLp_of_trace_bound measure habsolutelyContinuous constant hconstant htrace (first + second)).coeFn_toLp,
            (memLp_of_trace_bound measure habsolutelyContinuous constant hconstant htrace first).coeFn_toLp,
            (memLp_of_trace_bound measure habsolutelyContinuous constant hconstant htrace second).coeFn_toLp,
            Lp.coeFn_add
              ((memLp_of_trace_bound measure habsolutelyContinuous constant hconstant htrace first).toLp
                (fun point => H1Graph.fnL first.val point))
              ((memLp_of_trace_bound measure habsolutelyContinuous constant hconstant htrace second).toLp
                (fun point => H1Graph.fnL second.val point)),
            habsolutelyContinuous.ae_le (Lp.coeFn_add (H1Graph.fnL first.val) (H1Graph.fnL second.val))]
          with point hadd hfirst hsecond hsum hsource
        rw [hadd, hsum, Pi.add_apply, hfirst, hsecond]
        simpa only [Submodule.coe_add, map_add, Pi.add_apply] using hsource
      map_smul' := by
        intro scalar function
        apply Lp.ext
        filter_upwards
          [(memLp_of_trace_bound measure habsolutelyContinuous constant hconstant htrace (scalar • function)).coeFn_toLp,
            (memLp_of_trace_bound measure habsolutelyContinuous constant hconstant htrace function).coeFn_toLp,
            Lp.coeFn_smul scalar
              ((memLp_of_trace_bound measure habsolutelyContinuous constant hconstant htrace function).toLp
                (fun point => H1Graph.fnL function.val point)),
            habsolutelyContinuous.ae_le (Lp.coeFn_smul scalar (H1Graph.fnL function.val))]
          with point hscaled hfunction htarget hsource
        simp only [RingHom.id_apply]
        rw [hscaled, htarget, Pi.smul_apply, hfunction]
        simpa only [Submodule.coe_smul, map_smul, Pi.smul_apply] using hsource }
    (Real.sqrt constant) (by
      intro function
      let lifted := (memLp_of_trace_bound measure habsolutelyContinuous constant hconstant htrace function).toLp
        (fun point => H1Graph.fnL function.val point)
      have hsquare : ‖lifted‖ ^ (2 : ℕ) ≤ constant * ‖function.val‖ ^ (2 : ℕ) := by
        have hnorm : ENNReal.ofReal (‖lifted‖ ^ (2 : ℕ)) =
            ∫⁻ point, ENNReal.ofReal (H1Graph.fnL function.val point ^ (2 : ℕ)) ∂measure := by
          rw [norm_sq_l2]
          rw [ofReal_integral_eq_lintegral_ofReal (Lp.memLp lifted).integrable_sq
            (Eventually.of_forall fun point => sq_nonneg _)]
          apply lintegral_congr_ae
          filter_upwards
            [(memLp_of_trace_bound measure habsolutelyContinuous constant hconstant htrace function).coeFn_toLp]
            with point hpoint
          rw [hpoint]
        exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hconstant (sq_nonneg _))).mp
          (hnorm.trans_le (htrace function))
      have hsqrt := Real.sq_sqrt hconstant
      have hscaled := congrArg (fun number : ℝ => number * ‖function.val‖ ^ (2 : ℕ)) hsqrt
      have hproduct := mul_nonneg (Real.sqrt_nonneg constant) (norm_nonneg function.val)
      change ‖lifted‖ ≤ Real.sqrt constant * ‖function.val‖
      exact (sq_le_sq₀ (norm_nonneg _) hproduct).mp (by rw [mul_pow,hsqrt]; exact hsquare))

theorem valueMap_ae
    (measure : Measure (EuclideanSpace ℝ (Fin dimension)))
    (habsolutelyContinuous : measure ≪ volume.restrict region)
    (constant : ℝ) (hconstant : 0 ≤ constant)
    (htrace : ∀ function : H1Graph.H01 volume region,
      (∫⁻ point, ENNReal.ofReal (H1Graph.fnL function.val point ^ (2 : ℕ)) ∂measure) ≤
        ENNReal.ofReal (constant * ‖function.val‖ ^ (2 : ℕ)))
    (function : H1Graph.H01 volume region) :
    valueMap measure habsolutelyContinuous constant hconstant htrace function =ᵐ[measure]
      fun point => H1Graph.fnL function.val point :=
  (memLp_of_trace_bound measure habsolutelyContinuous constant hconstant htrace function).coeFn_toLp

def functional
    (measure : Measure (EuclideanSpace ℝ (Fin dimension))) [IsFiniteMeasure measure]
    (habsolutelyContinuous : measure ≪ volume.restrict region)
    (constant : ℝ) (hconstant : 0 ≤ constant)
    (htrace : ∀ function : H1Graph.H01 volume region,
      (∫⁻ point, ENNReal.ofReal (H1Graph.fnL function.val point ^ (2 : ℕ)) ∂measure) ≤
        ENNReal.ofReal (constant * ‖function.val‖ ^ (2 : ℕ))) :
    H1Graph.H01 volume region →L[ℝ] ℝ :=
  (innerSL ℝ ((memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ)))).comp
    (valueMap measure habsolutelyContinuous constant hconstant htrace)

theorem functional_apply
    (measure : Measure (EuclideanSpace ℝ (Fin dimension))) [IsFiniteMeasure measure]
    (habsolutelyContinuous : measure ≪ volume.restrict region)
    (constant : ℝ) (hconstant : 0 ≤ constant)
    (htrace : ∀ function : H1Graph.H01 volume region,
      (∫⁻ point, ENNReal.ofReal (H1Graph.fnL function.val point ^ (2 : ℕ)) ∂measure) ≤
        ENNReal.ofReal (constant * ‖function.val‖ ^ (2 : ℕ)))
    (function : H1Graph.H01 volume region) :
    functional measure habsolutelyContinuous constant hconstant htrace function =
      ∫ point, H1Graph.fnL function.val point ∂measure := by
  change inner ℝ ((memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ)))
    (valueMap measure habsolutelyContinuous constant hconstant htrace function) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp,
    valueMap_ae measure habsolutelyContinuous constant hconstant htrace function]
    with point hone hfunction
  have hh : ((memLp_const (μ:=measure) (p:=2) (1:ℝ)).toLp (fun _ => (1:ℝ))) point = 1 := hone
  simp only [Real.inner_apply, hh, hfunction, one_mul, mul_one]

theorem exists_weighted_dirichlet_solution
    (center : EuclideanSpace ℝ (Fin 3)) (radius : ℝ)
    (coefficient : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hmeasurable : AEStronglyMeasurable coefficient (volume.restrict (Metric.ball center radius)))
    (coefficientBound : ℝ)
    (hcoefficientBound : ∀ᵐ point ∂volume.restrict (Metric.ball center radius),
      ‖coefficient point‖ ≤ coefficientBound)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hcoercive : ∀ᵐ point ∂volume.restrict (Metric.ball center radius),
      ∀ vector : EuclideanSpace ℝ (Fin 3), ellipticity * ‖vector‖ ^ (2 : ℕ) ≤
        inner ℝ (coefficient point vector) vector)
    (measure : Measure (EuclideanSpace ℝ (Fin 3))) [IsFiniteMeasure measure]
    (habsolutelyContinuous : measure ≪ volume.restrict (Metric.ball center radius))
    (constant : ℝ) (hconstant : 0 ≤ constant)
    (htrace : ∀ function : H1Graph.H01 volume (Metric.ball center radius),
      (∫⁻ point, ENNReal.ofReal (H1Graph.fnL function.val point ^ (2 : ℕ)) ∂measure) ≤
        ENNReal.ofReal (constant * ‖function.val‖ ^ (2 : ℕ))) :
    ∃ function : H1Graph.H01 volume (Metric.ball center radius), ∀ test : H1Graph.H01 volume (Metric.ball center radius),
      (∫ point in Metric.ball center radius,
        inner ℝ (coefficient point (H1Graph.gradL function.val point))
          (H1Graph.gradL test.val point)) =
        ∫ point, H1Graph.fnL test.val point ∂measure := by
  obtain ⟨function, hequation⟩ := MeasurableDirichletForm.exists_dirichlet_solution center radius
    coefficient hmeasurable coefficientBound hcoefficientBound ellipticity hellipticity hcoercive
    (functional measure habsolutelyContinuous constant hconstant htrace)
  refine ⟨function, ?_⟩
  intro test
  exact (hequation test).trans
    (functional_apply measure habsolutelyContinuous constant hconstant htrace test)

end

end JSPPenrose.WeightedH01Source
