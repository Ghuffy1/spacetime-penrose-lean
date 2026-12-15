import SourcedFields
import JSPPenrose.FiniteScalarCalculus
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.IntrinsicFixedProfileSecondMap
open Bundle FiberBundle Filter Manifold Set CoupledWarp
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
theorem slopeNormSq_nonneg (data : SmoothInitialData M) (function : M → ℝ) (point : M) :
    0 ≤ slopeNormSq data function point := data.metric_nonneg point _

theorem height_equation (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) :
    heightResidual (profileLapse scale) (slopeNormSq data function point)
      (height data prescribed function scale hscale point) = prescribed point := by
  have h := profileHeight_equation scale hscale
    (prescribed point, Real.sqrt (slopeNormSq data function point))
  simpa only [height, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (slopeNormSq_nonneg data function point)] using h

theorem denominator_pos (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) :
    0 < denominator data prescribed function scale hscale point := by
  have hnorm := slopeNormSq_nonneg data function point
  dsimp only [denominator]
  positivity

theorem conformalWeight_pos (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) :
    0 < conformalWeight data prescribed function scale hscale point :=
  mul_pos (mul_pos (Real.exp_pos _) (profileLapse_pos scale _))
    (Real.sqrt_pos.mpr (denominator_pos data prescribed function scale hscale point))
theorem height_contMDiffAt_one (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) {point : M}
    (hprescribed : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed point)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (height data prescribed function scale hscale) point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hgradient := data.gradient_contMDiffAt_one hfunction
  have hnorm : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (slopeNormSq data function) point :=
    hgradient.inner_bundle hgradient
  let parameter : M → ℝ × ℝ := fun other => (prescribed other, slopeNormSq data function other)
  let base : (ℝ × ℝ) × ℝ := (parameter point, height data prescribed function scale hscale point)
  have hparameter : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ × ℝ) 1 parameter point :=
    hprescribed.prodMk_space hnorm
  have hbasePositive : 0 < 1 + profileLapse scale base.2 ^ 2 * base.1.2 :=
    denominator_pos data prescribed function scale hscale point
  have hzero : normSquareResidual (profileLapse scale) base = 0 :=
    sub_eq_zero.mpr (height_equation data prescribed function scale hscale point)
  have hvertical : fderiv ℝ (normSquareResidual (profileLapse scale)) base (0, 1) =
      normSquareResponse (profileLapse scale) base.2 base.1.2 / 4 := by
    simpa only [mul_one, mul_zero, add_zero, sub_zero, Prod.fst_zero, Prod.snd_zero] using
      fderiv_normSquareResidual_apply (profileLapse scale) (profileLapse_contDiff scale)
        (profileLapse_pos scale) base (0, 1) hbasePositive
  have hverticalNonzero : fderiv ℝ (normSquareResidual (profileLapse scale)) base (0, 1) ≠ 0 := by
    rw [hvertical]
    exact div_ne_zero (normSquareResponse_pos (profileLapse scale) (profileLapse_pos scale)
      (profileLapse_monotone hscale.le) _ _ (slopeNormSq_nonneg data function point)).ne' (by norm_num)
  obtain ⟨localHeight, neighborhood, ambientNeighborhood, hopen, hparameterPoint,
      _hambientOpen, _hbase, _hsubset, hsmooth, _hcenter, hlocalEquation,
      _hunique, _hderivative⟩ :=
    exists_smooth_implicit_height (normSquareResidual (profileLapse scale)) (normSquareDomain (profileLapse scale))
      (normSquareDomain_isOpen (profileLapse scale) (profileLapse_contDiff scale).continuous)
      (normSquareResidual_smooth (profileLapse scale) (profileLapse_contDiff scale))
      base hbasePositive hverticalNonzero
  have hnear : ∀ᶠ other in 𝓝 point, parameter other ∈ neighborhood :=
    hparameter.continuousAt.preimage_mem_nhds (hopen.mem_nhds hparameterPoint)
  have hequal : height data prescribed function scale hscale =ᶠ[𝓝 point] localHeight ∘ parameter := by
    filter_upwards [hnear] with other hother
    have hlocal := (hlocalEquation (parameter other) hother).2
    rw [hzero] at hlocal
    exact (heightResidual_strictMono (profileLapse scale) (fun time => (profileLapse_pos scale time).le)
      (profileLapse_monotone hscale.le) (slopeNormSq_nonneg data function other)).injective
        ((height_equation data prescribed function scale hscale other).trans (sub_eq_zero.mp hlocal).symm)
  have hlocalSmooth := (((hsmooth (parameter point) hparameterPoint).contDiffAt
    (hopen.mem_nhds hparameterPoint)).of_le (by simp)).comp_contMDiffAt hparameter
  exact hlocalSmooth.congr_of_eventuallyEq hequal

theorem slopeNormSq_contMDiffAt_one (data : SmoothInitialData M) (function : M → ℝ) {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (slopeNormSq data function) point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  exact (data.gradient_contMDiffAt_one hfunction).inner_bundle (data.gradient_contMDiffAt_one hfunction)
omit [IsManifold (𝓡∂ 3) ∞ M] in
private theorem mvfderiv_pair_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {first : M → E} {second : M → F} {point : M}
    (hfirst : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, E) first point)
    (hsecond : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, F) second point)
    (direction : SpatialTangent point) :
    mvfderiv (I := 𝓡∂ 3) (fun other => (first other, second other)) point direction =
      (mvfderiv (I := 𝓡∂ 3) first point direction,
        mvfderiv (I := 𝓡∂ 3) second point direction) := by
  have h : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ,E×F) (fun y => (first y,second y)) point
      ((mfderiv (𝓡∂ 3) 𝓘(ℝ,E) first point).prod (mfderiv (𝓡∂ 3) 𝓘(ℝ,F) second point)) :=
    ⟨hfirst.continuousAt.prodMk hsecond.continuousAt,hfirst.hasMFDerivAt.2.prodMk hsecond.hasMFDerivAt.2⟩
  exact congrArg (fun d => d direction) h.mfderiv

omit [IsManifold (𝓡∂ 3) ∞ M] in
private theorem mvfderiv_comp_fderiv_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {inner : M → E} {outer : E → F} {point : M}
    (hinner : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, E) inner point)
    (houter : DifferentiableAt ℝ outer (inner point)) (direction : SpatialTangent point) :
    mvfderiv (I := 𝓡∂ 3) (outer ∘ inner) point direction =
      fderiv ℝ outer (inner point) (mvfderiv (I := 𝓡∂ 3) inner point direction) := by
  have h := houter.hasFDerivAt.hasMFDerivAt.comp point hinner.hasMFDerivAt
  exact congrArg (fun d => d direction) h.mfderiv

theorem slopeNormSq_differential (data : SmoothInitialData M) {function : M → ℝ}
    {point : M} (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)
    (direction : SpatialTangent point) :
    mvfderiv (I := 𝓡∂ 3) (slopeNormSq data function) point direction =
      2 * data.hessianTensor function point direction (data.gradient function point) := by
  have hgradient := (data.gradient_contMDiffAt_one hfunction).mdifferentiableAt (by norm_num)
  have hmetric := data.connection_metricDerivative_zero direction hgradient hgradient
  unfold SmoothInitialData.tensorDerivativeOnFields at hmetric
  rw [data.metric.symm point (data.gradient function point)
    (data.connection (data.gradient function) point direction)] at hmetric
  change mvfderiv (I := 𝓡∂ 3)
      (fun other => data.metric.inner other (data.gradient function other) (data.gradient function other))
        point direction =
    2 * data.metric.inner point (data.connection (data.gradient function) point direction)
      (data.gradient function point)
  linarith

theorem height_differential_of_two (data : SmoothInitialData M)
    (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale) {point : M}
    (hprescribed : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed point)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)
    (direction : SpatialTangent point) :
    mvfderiv (I := 𝓡∂ 3) (height data prescribed function scale hscale) point direction =
      (normSquareResponse (profileLapse scale) (height data prescribed function scale hscale point)
        (slopeNormSq data function point))⁻¹ *
          (4 * mvfderiv (I := 𝓡∂ 3) prescribed point direction -
            fluxWeight data prescribed function scale hscale point ^ 2 *
              data.hessianTensor function point direction (data.gradient function point)) := by
  have hheight := (height_contMDiffAt_one data prescribed function scale hscale
    hprescribed hfunction).mdifferentiableAt (by norm_num)
  have hnorm := (slopeNormSq_contMDiffAt_one data function hfunction).mdifferentiableAt (by norm_num)
  have hvalue := hprescribed.mdifferentiableAt (by norm_num)
  let parameter : M → (ℝ × ℝ) × ℝ := fun other =>
    ((prescribed other, slopeNormSq data function other), height data prescribed function scale hscale other)
  have hparameter : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) parameter point :=
    (hvalue.prodMk_space hnorm).prodMk_space hheight
  have hdenominator : 0 < 1 + profileLapse scale (parameter point).2 ^ 2 * (parameter point).1.2 :=
    denominator_pos data prescribed function scale hscale point
  have hresidual : DifferentiableAt ℝ (normSquareResidual (profileLapse scale)) (parameter point) :=
    ((normSquareResidual_smooth (profileLapse scale) (profileLapse_contDiff scale)
      (parameter point) hdenominator).contDiffAt
        ((normSquareDomain_isOpen (profileLapse scale) (profileLapse_contDiff scale).continuous).mem_nhds
          hdenominator)).differentiableAt (by simp)
  have hzero : normSquareResidual (profileLapse scale) ∘ parameter = (0 : M → ℝ) := by
    funext other
    exact sub_eq_zero.mpr (height_equation data prescribed function scale hscale other)
  have hparameterDerivative : mvfderiv (I := 𝓡∂ 3) parameter point direction =
      ((mvfderiv (I := 𝓡∂ 3) prescribed point direction,
        mvfderiv (I := 𝓡∂ 3) (slopeNormSq data function) point direction),
          mvfderiv (I := 𝓡∂ 3) (height data prescribed function scale hscale) point direction) := by
    rw [show parameter = (fun other =>
      ((prescribed other, slopeNormSq data function other), height data prescribed function scale hscale other)) from rfl]
    rw [mvfderiv_pair_apply (hvalue.prodMk_space hnorm) hheight, mvfderiv_pair_apply hvalue hnorm]
  have hchain := mvfderiv_comp_fderiv_apply hparameter hresidual direction
  rw [hzero, mvfderiv_zero, _root_.zero_apply, hparameterDerivative,
    fderiv_normSquareResidual_apply (profileLapse scale) (profileLapse_contDiff scale)
      (profileLapse_pos scale) _ _ hdenominator] at hchain
  dsimp only [parameter] at hchain
  rw [slopeNormSq_differential data hfunction direction] at hchain
  have hresponse := normSquareResponse_pos (profileLapse scale) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le) (height data prescribed function scale hscale point)
      (slopeNormSq data function point) (slopeNormSq_nonneg data function point)
  have hweight : fluxWeight data prescribed function scale hscale point ^ 2 =
      profileLapse scale (height data prescribed function scale hscale point) ^ 2 /
        (1 + profileLapse scale (height data prescribed function scale hscale point) ^ 2 *
          slopeNormSq data function point) := by
    have hd : 0 ≤ 1 + profileLapse scale (height data prescribed function scale hscale point)^2 *
        slopeNormSq data function point := hdenominator.le
    simp only [fluxWeight, normSquareFluxWeight, div_pow, Real.sq_sqrt hd]
  rw [hweight]
  apply (mul_left_cancel₀ hresponse.ne')
  rw [mul_inv_cancel_left₀ hresponse.ne']
  generalize hD : 1 + profileLapse scale (height data prescribed function scale hscale point)^2 *
    slopeNormSq data function point = d at hchain ⊢
  have hd : d ≠ 0 := hD ▸ hdenominator.ne'
  field_simp [hd] at hchain ⊢
  nlinarith only [hchain]
end JSPPenrose.IntrinsicFixedProfileSecondMap

