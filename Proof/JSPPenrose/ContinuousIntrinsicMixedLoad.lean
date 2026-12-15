module

public import JSPPenrose.ContinuousIntrinsicWeightedForm

/-!
A scalar L2 load and a continuous tangent field with L2 magnitude give a
bounded functional on the original mixed energy completion. The integral
and completion proofs reuse the smooth-load construction at order zero.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance continuousMixedLoadMeasurableSpace : MeasurableSpace M := borel M
local instance continuousMixedLoadBorelSpace : BorelSpace M := ⟨rfl⟩

structure ContinuousIntrinsicMixedLoad (data : SmoothInitialData M) (domain : Set M) where
  bulk : M → ℝ
  bulk_memLp : MemLp bulk 2 data.volume
  drift : SpatialVectorField M
  drift_continuous : ∀ point ∈ domain, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
    (fun other => TotalSpace.mk' SpatialPoint other (drift other)) point
  drift_memLp : MemLp (domain.indicator (fun point => data.tangentNorm point (drift point))) 2 data.volume

namespace ContinuousIntrinsicMixedLoad

variable {data : SmoothInitialData M} {domain : Set M}

def magnitude (load : ContinuousIntrinsicMixedLoad data domain) : M → ℝ :=
  domain.indicator (fun point => data.tangentNorm point (load.drift point))

def magnitudeLp (load : ContinuousIntrinsicMixedLoad data domain) : Lp ℝ 2 data.volume :=
  load.drift_memLp.toLp load.magnitude

def bulkLp (load : ContinuousIntrinsicMixedLoad data domain) : Lp ℝ 2 data.volume :=
  load.bulk_memLp.toLp load.bulk

def driftDensity (load : ContinuousIntrinsicMixedLoad data domain) (function : M → ℝ) (point : M) : ℝ :=
  data.metric.inner point (load.drift point) (data.gradient function point)

variable (hcompact : IsCompact (closure domain))

private theorem gradient_zero_outside (function : EnergyGenerator data domain hcompact)
    {point : M} (hpoint : point ∉ domain) :
    data.gradient (EnergyGenerator.toSmooth data hcompact function) point = 0 := by
  have hgerm := generator_zero_near_artificial_boundary
    (EnergyGenerator.toSmooth data hcompact function) hpoint
  rw [data.gradient_eq_of_eventuallyEq hgerm]
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  unfold SmoothInitialData.gradient
  simp only [mvfderiv_zero, map_zero]

theorem driftDensity_continuous (load : ContinuousIntrinsicMixedLoad data domain)
    (function : EnergyGenerator data domain hcompact) :
    Continuous (load.driftDensity (EnergyGenerator.toSmooth data hcompact function)) := by
  apply continuous_iff_continuousAt.mpr
  intro point
  by_cases hpoint : point ∈ domain
  · letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
      ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
    have hsmooth : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 0
        (load.driftDensity (EnergyGenerator.toSmooth data hcompact function)) point :=
      (load.drift_continuous point hpoint).inner_bundle
        ((data.gradient_smooth ((EnergyGenerator.toSmooth data hcompact function).property.1.contMDiffAt (x := point))).of_le (by simp))
    exact hsmooth.continuousAt
  · have hgerm := generator_zero_near_artificial_boundary
      (EnergyGenerator.toSmooth data hcompact function) hpoint
    have hzero : load.driftDensity (EnergyGenerator.toSmooth data hcompact function) =ᶠ[𝓝 point] 0 := by
      filter_upwards [hgerm.eventuallyEq_nhds] with other hother
      have hgradient : data.gradient (EnergyGenerator.toSmooth data hcompact function) other = 0 := by
        rw [data.gradient_eq_of_eventuallyEq hother]
        letI : RiemannianBundle (SpatialTangent : M → Type _) :=
          ⟨data.metric.toRiemannianMetric⟩
        unfold SmoothInitialData.gradient
        simp only [mvfderiv_zero, map_zero]
      simp only [driftDensity, hgradient, map_zero, Pi.zero_apply]
    exact hzero.continuousAt

theorem driftDensity_bound (load : ContinuousIntrinsicMixedLoad data domain)
    (function : EnergyGenerator data domain hcompact) (point : M) :
    |load.driftDensity (EnergyGenerator.toSmooth data hcompact function) point| ≤
      load.magnitude point * EnergyGenerator.gradientSize data hcompact function point := by
  by_cases hpoint : point ∈ domain
  · rw [magnitude, indicator_of_mem hpoint]
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    rw [data.tangentNorm_eq_bundle_norm]
    change |inner ℝ (load.drift point) (data.gradient (EnergyGenerator.toSmooth data hcompact function) point)| ≤
      ‖load.drift point‖ * data.tangentNorm point (data.gradient (EnergyGenerator.toSmooth data hcompact function) point)
    rw [data.tangentNorm_eq_bundle_norm]
    exact abs_real_inner_le_norm _ _
  · have hzero := gradient_zero_outside hcompact function hpoint
    simp only [driftDensity, magnitude, indicator_of_notMem hpoint, hzero, map_zero, abs_zero, zero_mul, le_refl]

theorem driftDensity_integrable (load : ContinuousIntrinsicMixedLoad data domain)
    (function : EnergyGenerator data domain hcompact) :
    Integrable (load.driftDensity (EnergyGenerator.toSmooth data hcompact function)) data.volume := by
  have hproduct := load.drift_memLp.integrable_mul (EnergyGenerator.gradientSize_memLp data hcompact function)
  apply hproduct.mono' (load.driftDensity_continuous hcompact function).aestronglyMeasurable
  exact Eventually.of_forall fun point => by
    simpa only [Real.norm_eq_abs, magnitude, Pi.mul_apply] using load.driftDensity_bound hcompact function point

def driftPairing (load : ContinuousIntrinsicMixedLoad data domain)
    (function : EnergyGenerator data domain hcompact) : ℝ :=
  ∫ point, load.driftDensity (EnergyGenerator.toSmooth data hcompact function) point ∂data.volume

theorem driftPairing_bound (load : ContinuousIntrinsicMixedLoad data domain)
    (function : EnergyGenerator data domain hcompact) :
    |load.driftPairing hcompact function| ≤ ‖load.magnitudeLp‖ * ‖function‖ := by
  have hproduct := load.drift_memLp.integrable_mul (EnergyGenerator.gradientSize_memLp data hcompact function)
  have hintegral : (∫ point, load.magnitude point * EnergyGenerator.gradientSize data hcompact function point ∂data.volume) =
      inner ℝ load.magnitudeLp (EnergyGenerator.gradientSizeLp data hcompact function) := by
    simpa +instances only [magnitudeLp, magnitude, EnergyGenerator.gradientSizeLp, Real.inner_apply] using!
      (EllipticPdes.H1Graph.inner_toLp_toLp load.drift_memLp
        (EnergyGenerator.gradientSize_memLp data hcompact function)).symm
  calc
    |load.driftPairing hcompact function| ≤
        ∫ point, |load.driftDensity (EnergyGenerator.toSmooth data hcompact function) point| ∂data.volume :=
      abs_integral_le_integral_abs
    _ ≤ ∫ point, load.magnitude point * EnergyGenerator.gradientSize data hcompact function point ∂data.volume := by
      apply integral_mono
        (by simpa only [Real.norm_eq_abs] using (load.driftDensity_integrable hcompact function).norm)
        hproduct
      exact load.driftDensity_bound hcompact function
    _ = inner ℝ load.magnitudeLp (EnergyGenerator.gradientSizeLp data hcompact function) := hintegral
    _ ≤ ‖load.magnitudeLp‖ * ‖EnergyGenerator.gradientSizeLp data hcompact function‖ := real_inner_le_norm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (EnergyGenerator.gradientSizeLp_norm_le data hcompact function) (norm_nonneg _)

theorem bulkDensity_integrable (load : ContinuousIntrinsicMixedLoad data domain)
    (function : EnergyGenerator data domain hcompact) :
    Integrable (fun point => load.bulk point *
      (EnergyGenerator.toSmooth data hcompact function : M → ℝ) point) data.volume :=
  load.bulk_memLp.integrable_mul (EnergyGenerator.value_memLp data hcompact function)

private theorem gradient_add (first second : EnergyGenerator data domain hcompact) (point : M) :
    data.gradient (EnergyGenerator.toSmooth data hcompact (first + second)) point =
      data.gradient (EnergyGenerator.toSmooth data hcompact first) point +
        data.gradient (EnergyGenerator.toSmooth data hcompact second) point := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  change data.gradient ((EnergyGenerator.toSmooth data hcompact first : M → ℝ) +
    (EnergyGenerator.toSmooth data hcompact second : M → ℝ)) point = _
  unfold SmoothInitialData.gradient
  rw [mvfderiv_add ((EnergyGenerator.toSmooth data hcompact first).property.1.mdifferentiableAt (by simp))
    ((EnergyGenerator.toSmooth data hcompact second).property.1.mdifferentiableAt (by simp)), map_add]

private theorem gradient_smul (scalar : ℝ) (function : EnergyGenerator data domain hcompact) (point : M) :
    data.gradient (EnergyGenerator.toSmooth data hcompact (scalar • function)) point =
      scalar • data.gradient (EnergyGenerator.toSmooth data hcompact function) point := by
  change data.gradient (fun point => scalar *
    (EnergyGenerator.toSmooth data hcompact function : M → ℝ) point) point = _
  simpa only [zero_add] using data.gradient_affine
    ((EnergyGenerator.toSmooth data hcompact function).property.1.mdifferentiableAt (by simp)) 0 scalar

def generatorFunctional (load : ContinuousIntrinsicMixedLoad data domain) :
    EnergyGenerator data domain hcompact →L[ℝ] ℝ :=
  LinearMap.mkContinuous {
    toFun := load.driftPairing hcompact
    map_add' := by
      intro first second
      have hdensity : load.driftDensity (EnergyGenerator.toSmooth data hcompact (first + second)) = fun point =>
          load.driftDensity (EnergyGenerator.toSmooth data hcompact first) point +
            load.driftDensity (EnergyGenerator.toSmooth data hcompact second) point := by
        funext point
        simp only [driftDensity, gradient_add hcompact, map_add]
      simpa only [driftPairing, hdensity] using
        integral_add (load.driftDensity_integrable hcompact first) (load.driftDensity_integrable hcompact second)
    map_smul' := by
      intro scalar function
      have hdensity : load.driftDensity (EnergyGenerator.toSmooth data hcompact (scalar • function)) = fun point =>
          scalar * load.driftDensity (EnergyGenerator.toSmooth data hcompact function) point := by
        funext point
        simp only [driftDensity, gradient_smul hcompact, map_smul, smul_eq_mul]
      simpa only [driftPairing, hdensity, RingHom.id_apply, smul_eq_mul] using
        integral_const_mul scalar (load.driftDensity (EnergyGenerator.toSmooth data hcompact function))
  } ‖load.magnitudeLp‖ (fun function => by
    change ‖load.driftPairing hcompact function‖ ≤ ‖load.magnitudeLp‖ * ‖function‖
    simpa only [Real.norm_eq_abs] using load.driftPairing_bound hcompact function)

def functional (load : ContinuousIntrinsicMixedLoad data domain) : IntrinsicH1 data domain hcompact →L[ℝ] ℝ :=
  (innerSL ℝ load.bulkLp).comp (IntrinsicH1.valueMap data hcompact) +
    (load.generatorFunctional hcompact).fromCompletion

theorem functional_coe (load : ContinuousIntrinsicMixedLoad data domain)
    (function : EnergyGenerator data domain hcompact) :
    load.functional hcompact (function : IntrinsicH1 data domain hcompact) =
      (∫ point, load.bulk point * (EnergyGenerator.toSmooth data hcompact function : M → ℝ) point ∂data.volume) +
      (∫ point, load.driftDensity (EnergyGenerator.toSmooth data hcompact function) point ∂data.volume) := by
  change inner ℝ load.bulkLp (IntrinsicH1.valueMap data hcompact function) +
    (load.generatorFunctional hcompact).fromCompletion function = _
  rw [IntrinsicH1.valueMap_coe, ContinuousLinearMap.fromCompletion_apply_coe]
  have hbulk : inner ℝ load.bulkLp (EnergyGenerator.valueLp data hcompact function) =
      ∫ point, load.bulk point * (EnergyGenerator.toSmooth data hcompact function : M → ℝ) point ∂data.volume := by
    simpa only [bulkLp, EnergyGenerator.valueLp, Real.inner_apply] using
      EllipticPdes.H1Graph.inner_toLp_toLp load.bulk_memLp (EnergyGenerator.value_memLp data hcompact function)
  exact congrArg (fun value => value + load.driftPairing hcompact function) hbulk

theorem functional_bound (load : ContinuousIntrinsicMixedLoad data domain)
    (function : IntrinsicH1 data domain hcompact) :
    |load.functional hcompact function| ≤ (‖load.bulkLp‖ + ‖load.magnitudeLp‖) * ‖function‖ := by
  have hdrift : |(load.generatorFunctional hcompact).fromCompletion function| ≤
      ‖load.magnitudeLp‖ * ‖function‖ := by
    refine UniformSpace.Completion.induction_on function ?_ ?_
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · intro generator
      simpa only [ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe,
        generatorFunctional, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk] using
        load.driftPairing_bound hcompact generator
  have hbulk : |inner ℝ load.bulkLp (IntrinsicH1.valueMap data hcompact function)| ≤
      ‖load.bulkLp‖ * ‖function‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (IntrinsicH1.valueMap_norm_le data hcompact function) (norm_nonneg _))
  change |inner ℝ load.bulkLp (IntrinsicH1.valueMap data hcompact function) +
    (load.generatorFunctional hcompact).fromCompletion function| ≤ _
  calc
    _ ≤ |inner ℝ load.bulkLp (IntrinsicH1.valueMap data hcompact function)| +
        |(load.generatorFunctional hcompact).fromCompletion function| := abs_add_le _ _
    _ ≤ ‖load.bulkLp‖ * ‖function‖ + ‖load.magnitudeLp‖ * ‖function‖ := add_le_add hbulk hdrift
    _ = _ := (add_mul _ _ _).symm

theorem functional_norm_le (load : ContinuousIntrinsicMixedLoad data domain) :
    ‖load.functional hcompact‖ ≤ ‖load.bulkLp‖ + ‖load.magnitudeLp‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro function
  simpa only [Real.norm_eq_abs] using load.functional_bound hcompact function

theorem existsUnique_weighted_solution (load : ContinuousIntrinsicMixedLoad data domain)
    (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (poincare : ℝ) (hpoincare : 0 ≤ poincare)
    (hvalue : ∀ function : IntrinsicH1 data domain hcompact,
      ‖IntrinsicH1.valueMap data hcompact function‖ ^ 2 ≤
        poincare * IntrinsicH1.dirichletForm data hcompact function function) :
    (∃! solution : IntrinsicH1 data domain hcompact,
      ∀ test, coefficient.form hcompact solution test = load.functional hcompact test) ∧
      ∀ solution : IntrinsicH1 data domain hcompact,
        (∀ test, coefficient.form hcompact solution test = load.functional hcompact test) →
        ‖solution‖ ≤ (poincare + 1) / coefficient.lower * (‖load.bulkLp‖ + ‖load.magnitudeLp‖) := by
  obtain ⟨hexists, hbound⟩ := coefficient.existsUnique_solution hcompact poincare hpoincare hvalue
    (load.functional hcompact)
  refine ⟨hexists, fun solution hequation => (hbound solution hequation).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (load.functional_norm_le hcompact)
    (div_nonneg (by linarith) coefficient.lower_pos.le)

end ContinuousIntrinsicMixedLoad

end

end JSPPenrose.ManifoldMixedGraph
