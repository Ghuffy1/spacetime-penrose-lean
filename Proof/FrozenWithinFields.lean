import FrozenBilinearFields
import JSPPenrose.IntrinsicWithinGradient

/-!
The canonical profile fields formed from the derivative within a closed
region. They agree with the original fields at every interior point.
-/


set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.IntrinsicFixedProfileWithin

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open CoupledWarp
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

def slopeNormSq (data : SmoothInitialData M) (region : Set M) (function : M → ℝ)
    (point : M) : ℝ :=
  data.metric.inner point (data.gradientWithin region function point)
    (data.gradientWithin region function point)

def height (data : SmoothInitialData M) (region : Set M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) : ℝ :=
  profileHeight scale hscale (prescribed point, Real.sqrt (slopeNormSq data region function point))

def denominator (data : SmoothInitialData M) (region : Set M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) : ℝ :=
  1 + profileLapse scale (height data region prescribed function scale hscale point) ^ 2 *
    slopeNormSq data region function point

def conformalWeight (data : SmoothInitialData M) (region : Set M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) : ℝ :=
  Real.exp (2 * height data region prescribed function scale hscale point) *
    profileLapse scale (height data region prescribed function scale hscale point) *
      Real.sqrt (denominator data region prescribed function scale hscale point)

def fluxWeight (data : SmoothInitialData M) (region : Set M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) : ℝ :=
  normSquareFluxWeight (profileLapse scale) (height data region prescribed function scale hscale point)
    (slopeNormSq data region function point)

def axialWeight (data : SmoothInitialData M) (region : Set M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) : ℝ :=
  normSquareAxialCoefficient (profileLapse scale)
    (height data region prescribed function scale hscale point) (slopeNormSq data region function point)

def correction (data : SmoothInitialData M) (region : Set M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) : ℝ :=
  ((profileSlope scale (height data region prescribed function scale hscale point) + 4) /
    normSquareResponse (profileLapse scale) (height data region prescribed function scale hscale point)
      (slopeNormSq data region function point)) * fluxWeight data region prescribed function scale hscale point ^ 2

def slopeVector (data : SmoothInitialData M) (region : Set M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) : SpatialVectorField M := fun point =>
  fluxWeight data region prescribed function scale hscale point • data.gradientWithin region function point

def tensorDrift (data : SmoothInitialData M) (region : Set M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) : SpatialVectorField M := fun point =>
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  MetricContraction.raiseIndex (data.secondFundamentalForm point)
      (slopeVector data region prescribed function scale hscale point) -
    (correction data region prescribed function scale hscale point *
      data.secondFundamentalForm point (slopeVector data region prescribed function scale hscale point)
        (data.gradientWithin region function point)) • data.gradientWithin region function point

def vectorLoad (data : SmoothInitialData M) (region : Set M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (homotopy : ℝ) : SpatialVectorField M := fun point =>
  (max (1 - homotopy) 0 * conformalWeight data region prescribed function scale hscale point) •
    tensorDrift data region prescribed function scale hscale point

omit [T2Space M] in
theorem slopeNormSq_nonneg (data : SmoothInitialData M) (region : Set M) (function : M → ℝ)
    (point : M) : 0 ≤ slopeNormSq data region function point := data.metric_nonneg point _

omit [T2Space M] in
theorem height_equation (data : SmoothInitialData M) (region : Set M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) :
    heightResidual (profileLapse scale) (slopeNormSq data region function point)
      (height data region prescribed function scale hscale point) = prescribed point := by
  have h := profileHeight_equation scale hscale
    (prescribed point, Real.sqrt (slopeNormSq data region function point))
  simpa only [height, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (slopeNormSq_nonneg data region function point)] using h

omit [T2Space M] in
theorem denominator_pos (data : SmoothInitialData M) (region : Set M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) :
    0 < denominator data region prescribed function scale hscale point := by
  have hnonnegative := slopeNormSq_nonneg data region function point
  dsimp only [denominator]
  positivity

omit [T2Space M] in
theorem conformalWeight_pos (data : SmoothInitialData M) (region : Set M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) :
    0 < conformalWeight data region prescribed function scale hscale point :=
  mul_pos (mul_pos (Real.exp_pos _) (profileLapse_pos scale _))
    (Real.sqrt_pos.mpr (denominator_pos data region prescribed function scale hscale point))

omit [T2Space M] in
theorem axialWeight_pos (data : SmoothInitialData M) (region : Set M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) :
    0 < axialWeight data region prescribed function scale hscale point :=
  div_pos (by norm_num) (mul_pos (denominator_pos data region prescribed function scale hscale point)
    (normSquareResponse_pos (profileLapse scale) (profileLapse_pos scale)
      (profileLapse_monotone hscale.le) _ _ (slopeNormSq_nonneg data region function point)))

omit [T2Space M] in
theorem height_contMDiffOn_one (data : SmoothInitialData M) (region : Set M)
    (hunique : UniqueMDiffOn (𝓡∂ 3) region) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale)
    (hprescribed : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed region)
    (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function region) :
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (height data region prescribed function scale hscale) region := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hgradient := data.gradientWithin_contMDiffOn_one hunique hfunction
  have hnorm : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (slopeNormSq data region function) region :=
    fun point hp => (hgradient point hp).inner_bundle (hgradient point hp)
  intro point hp
  let parameter : M → ℝ × ℝ := fun other => (prescribed other, slopeNormSq data region function other)
  let base : (ℝ × ℝ) × ℝ := (parameter point, height data region prescribed function scale hscale point)
  have hparameter : ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ × ℝ) 1 parameter region point :=
    (hprescribed point hp).prodMk_space (hnorm point hp)
  have hbasePositive : 0 < 1 + profileLapse scale base.2 ^ 2 * base.1.2 :=
    denominator_pos data region prescribed function scale hscale point
  have hzero : normSquareResidual (profileLapse scale) base = 0 :=
    sub_eq_zero.mpr (height_equation data region prescribed function scale hscale point)
  have hvertical : fderiv ℝ (normSquareResidual (profileLapse scale)) base (0, 1) =
      normSquareResponse (profileLapse scale) base.2 base.1.2 / 4 := by
    simpa only [mul_one, mul_zero, add_zero, sub_zero, Prod.fst_zero, Prod.snd_zero] using
      fderiv_normSquareResidual_apply (profileLapse scale) (profileLapse_contDiff scale)
        (profileLapse_pos scale) base (0, 1) hbasePositive
  have hverticalNonzero : fderiv ℝ (normSquareResidual (profileLapse scale)) base (0, 1) ≠ 0 := by
    rw [hvertical]
    exact div_ne_zero (normSquareResponse_pos (profileLapse scale) (profileLapse_pos scale)
      (profileLapse_monotone hscale.le) _ _ (slopeNormSq_nonneg data region function point)).ne' (by norm_num)
  obtain ⟨localHeight, neighborhood, ambientNeighborhood, hopen, hparameterPoint,
      _hambientOpen, _hbase, _hsubset, hsmooth, _hcenter, hlocalEquation,
      _hlocalUnique, _hderivative⟩ :=
    exists_smooth_implicit_height (normSquareResidual (profileLapse scale)) (normSquareDomain (profileLapse scale))
      (normSquareDomain_isOpen (profileLapse scale) (profileLapse_contDiff scale).continuous)
      (normSquareResidual_smooth (profileLapse scale) (profileLapse_contDiff scale))
      base hbasePositive hverticalNonzero
  have hnear : ∀ᶠ other in 𝓝[region] point, parameter other ∈ neighborhood :=
    hparameter.continuousWithinAt.preimage_mem_nhdsWithin (hopen.mem_nhds hparameterPoint)
  have hequal : height data region prescribed function scale hscale =ᶠ[𝓝[region] point]
      localHeight ∘ parameter := by
    filter_upwards [hnear] with other hother
    have hlocal := (hlocalEquation (parameter other) hother).2
    rw [hzero] at hlocal
    exact (heightResidual_strictMono (profileLapse scale) (fun time => (profileLapse_pos scale time).le)
      (profileLapse_monotone hscale.le) (slopeNormSq_nonneg data region function other)).injective
        ((height_equation data region prescribed function scale hscale other).trans (sub_eq_zero.mp hlocal).symm)
  have hlocalSmooth := (((hsmooth (parameter point) hparameterPoint).contDiffAt
    (hopen.mem_nhds hparameterPoint)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp_contMDiffWithinAt hparameter
  exact hlocalSmooth.congr_of_eventuallyEq hequal (hequal.self_of_nhdsWithin hp)

omit [T2Space M] in
theorem scalar_fields_contMDiffOn_one (data : SmoothInitialData M) (region : Set M)
    (hunique : UniqueMDiffOn (𝓡∂ 3) region) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale)
    (hprescribed : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed region)
    (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function region) :
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (conformalWeight data region prescribed function scale hscale) region ∧
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (axialWeight data region prescribed function scale hscale) region ∧
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (correction data region prescribed function scale hscale) region ∧
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (fluxWeight data region prescribed function scale hscale) region := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hheight := height_contMDiffOn_one data region hunique prescribed function scale hscale hprescribed hfunction
  have hgradient := data.gradientWithin_contMDiffOn_one hunique hfunction
  have hnorm : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (slopeNormSq data region function) region :=
    fun point hp => (hgradient point hp).inner_bundle (hgradient point hp)
  have hlapse := (((profileLapse_contDiff scale).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contMDiff).comp_contMDiffOn hheight
  have hslope := (((profileSlope_contDiff scale).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contMDiff).comp_contMDiffOn hheight
  have hdenominator : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1
      (denominator data region prescribed function scale hscale) region :=
    contMDiffOn_const.add ((hlapse.pow 2).mul hnorm)
  have hroot : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1
      (fun point => Real.sqrt (denominator data region prescribed function scale hscale point)) region :=
    fun point hp => ((Real.contDiffAt_sqrt (denominator_pos data region prescribed function scale hscale point).ne').of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)).comp_contMDiffWithinAt (hdenominator point hp)
  have hresponse : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (fun point =>
      normSquareResponse (profileLapse scale) (height data region prescribed function scale hscale point)
        (slopeNormSq data region function point)) region := by
    simp only [normSquareResponse, logarithmicSlope_profileLapse]
    exact contMDiffOn_const.add (hslope.mul (contMDiffOn_const.sub
        (hdenominator.inv₀ fun point _ => (denominator_pos data region prescribed function scale hscale point).ne')))
  have hresponsePos (point : M) := normSquareResponse_pos (profileLapse scale) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le) (height data region prescribed function scale hscale point)
      (slopeNormSq data region function point) (slopeNormSq_nonneg data region function point)
  have hflux : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (fluxWeight data region prescribed function scale hscale) region :=
    hlapse.div₀ hroot (fun point _ => (Real.sqrt_pos.mpr
      (denominator_pos data region prescribed function scale hscale point)).ne')
  refine ⟨?_, contMDiffOn_const.div₀ (hdenominator.mul hresponse)
    (fun point _ => (mul_pos (denominator_pos data region prescribed function scale hscale point)
      (hresponsePos point)).ne'),
    ((hslope.add contMDiffOn_const).div₀ hresponse (fun point _ => (hresponsePos point).ne')).mul (hflux.pow 2), hflux⟩
  exact (((((Real.contDiff_exp).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contMDiff).comp_contMDiffOn
    (contMDiffOn_const.mul hheight)).mul hlapse).mul hroot

omit [T2Space M] in
theorem slopeVector_contMDiffOn_one (data : SmoothInitialData M) (region : Set M)
    (hunique : UniqueMDiffOn (𝓡∂ 3) region) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale)
    (hprescribed : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed region)
    (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function region) :
    ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun point => TotalSpace.mk' SpatialPoint point
        (slopeVector data region prescribed function scale hscale point)) region :=
  (scalar_fields_contMDiffOn_one data region hunique prescribed function scale hscale hprescribed hfunction).2.2.2.smul_section
    (data.gradientWithin_contMDiffOn_one hunique hfunction)

omit [T2Space M] in
theorem fields_eq_of_mem_interior (data : SmoothInitialData M) (region : Set M)
    (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale)
    {point : M} (hpoint : point ∈ interior region) :
    height data region prescribed function scale hscale point =
        IntrinsicFixedProfileSecondMap.height data prescribed function scale hscale point ∧
    conformalWeight data region prescribed function scale hscale point =
        IntrinsicFixedProfileSecondMap.conformalWeight data prescribed function scale hscale point ∧
    axialWeight data region prescribed function scale hscale point =
        IntrinsicFixedProfileSecondMap.axialWeight data prescribed function scale hscale point ∧
    correction data region prescribed function scale hscale point =
        IntrinsicFixedProfileSecondMap.correction data prescribed function scale hscale point ∧
    fluxWeight data region prescribed function scale hscale point =
        IntrinsicFixedProfileSecondMap.fluxWeight data prescribed function scale hscale point ∧
    slopeVector data region prescribed function scale hscale point =
        IntrinsicFixedProfileSecondMap.slopeVector data prescribed function scale hscale point := by
  have hgradient := data.gradientWithin_eq_gradient_of_mem_interior region function hpoint
  simp only [height, conformalWeight, axialWeight, correction, fluxWeight, slopeVector,
    denominator, slopeNormSq, IntrinsicFixedProfileSecondMap.height,
    IntrinsicFixedProfileSecondMap.conformalWeight, IntrinsicFixedProfileSecondMap.axialWeight,
    IntrinsicFixedProfileSecondMap.correction, IntrinsicFixedProfileSecondMap.fluxWeight,
    IntrinsicFixedProfileSecondMap.slopeVector, IntrinsicFixedProfileSecondMap.denominator,
    IntrinsicFixedProfileSecondMap.slopeNormSq, hgradient, and_self]

theorem vectorLoad_contMDiffOn_one (data : SmoothInitialData M) (region : Set M)
    (hunique : UniqueMDiffOn (𝓡∂ 3) region) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (homotopy : ℝ)
    (hprescribed : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed region)
    (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function region) :
    ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun point => TotalSpace.mk' SpatialPoint point
        (vectorLoad data region prescribed function scale hscale homotopy point)) region := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hgradient := data.gradientWithin_contMDiffOn_one hunique hfunction
  have hfields := scalar_fields_contMDiffOn_one data region hunique prescribed function scale hscale hprescribed hfunction
  have hslope := slopeVector_contMDiffOn_one data region hunique prescribed function scale hscale hprescribed hfunction
  have hraised : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun point => TotalSpace.mk' SpatialPoint point (MetricContraction.raiseIndex
        (data.secondFundamentalForm point) (slopeVector data region prescribed function scale hscale point))) region := by
    intro point hp
    let e := trivializationAt SpatialPoint (SpatialTangent : M → Type _) point
    let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
    have hframe := e.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
    have he : point ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
    apply data.section_contMDiffWithinAt_of_metric_pairings hframe e.open_baseSet he hp _ (by simp)
    intro index
    have h := (ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := SpatialPoint) (F₂ := SpatialPoint)
      (((data.tensor_smooth.contMDiffAt (x := point)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contMDiffWithinAt)
      (hslope point hp) (((hframe.contMDiffAt e.open_baseSet he index).of_le (by simp)).contMDiffWithinAt))
    have hscalar := (contMDiffWithinAt_totalSpace_iff.mp h).2
    apply hscalar.congr_of_eventuallyEq_of_mem ?_ hp
    exact Eventually.of_forall fun other => by
      change inner ℝ (MetricContraction.raiseIndex (data.secondFundamentalForm other)
        (slopeVector data region prescribed function scale hscale other)) _ = _
      exact MetricContraction.raiseIndex_inner _ _ _
  have hpairing : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (fun point =>
      data.secondFundamentalForm point (slopeVector data region prescribed function scale hscale point)
        (data.gradientWithin region function point)) region := by
    intro point hp
    exact (contMDiffWithinAt_totalSpace_iff.mp (ContMDiffWithinAt.clm_bundle_apply₂
      (F₁ := SpatialPoint) (F₂ := SpatialPoint)
      (((data.tensor_smooth.contMDiffAt (x := point)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contMDiffWithinAt)
      (hslope point hp) (hgradient point hp))).2
  exact (contMDiffOn_const.mul hfields.1).smul_section
    (hraised.sub_section ((hfields.2.2.1.mul hpairing).smul_section hgradient))

omit [T2Space M] in
theorem vectorLoad_eq_of_mem_interior (data : SmoothInitialData M) (region : Set M)
    (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale) (homotopy : ℝ)
    {point : M} (hpoint : point ∈ interior region) :
    vectorLoad data region prescribed function scale hscale homotopy point =
      IntrinsicFixedProfileSecondMap.vectorLoad data prescribed function scale hscale homotopy point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hfields := fields_eq_of_mem_interior data region prescribed function scale hscale hpoint
  have hgrad := data.gradientWithin_eq_gradient_of_mem_interior region function hpoint
  have hdrift : tensorDrift data region prescribed function scale hscale point =
      IntrinsicFixedProfileSecondMap.tensorDrift data prescribed function scale hscale point := by
    apply ext_inner_right ℝ
    intro vector
    change data.metric.inner point (tensorDrift data region prescribed function scale hscale point) vector =
      data.metric.inner point (IntrinsicFixedProfileSecondMap.tensorDrift data prescribed function scale hscale point) vector
    rw [IntrinsicFixedProfileSecondMap.tensorDrift_pairing]
    simp only [tensorDrift, hfields.2.2.2.2.2, hfields.2.2.2.1, hgrad,
      map_sub, map_smul, sub_apply, _root_.smul_apply, smul_eq_mul]
    have raised (v w : SpatialTangent point) : data.metric.inner point (MetricContraction.raiseIndex (data.secondFundamentalForm point) v) w = data.secondFundamentalForm point v w := by
      change inner ℝ (MetricContraction.raiseIndex (data.secondFundamentalForm point) v) w = _
      exact MetricContraction.raiseIndex_inner (data.secondFundamentalForm point) v w
    rw [raised, data.gradient_pairing]
  simp only [vectorLoad, IntrinsicFixedProfileSecondMap.vectorLoad, hfields.2.1, hdrift]

end

end JSPPenrose.IntrinsicFixedProfileWithin
