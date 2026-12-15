import SharedPhysicalAxial
import PhysicalLoadContinuity
import JSPPenrose.FiniteHessianContinuity

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.IntrinsicFixedProfileSecondMap
open Bundle FiberBundle Filter Manifold Set CoupledWarp
open scoped ContDiff Manifold Topology
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

def axialWeight (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) : ℝ :=
  normSquareAxialCoefficient (profileLapse scale)
    (height data prescribed function scale hscale point) (slopeNormSq data function point)

theorem scalar_fields_contMDiffAt_one (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) {point : M}
    (hprescribed : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed point)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (conformalWeight data prescribed function scale hscale) point ∧
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (axialWeight data prescribed function scale hscale) point ∧
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (correction data prescribed function scale hscale) point ∧
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (fluxWeight data prescribed function scale hscale) point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have ht := height_contMDiffAt_one data prescribed function scale hscale hprescribed hfunction
  have hgradient := data.gradient_contMDiffAt_one hfunction
  have hr : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (slopeNormSq data function) point :=
    hgradient.inner_bundle hgradient
  have hl := ((profileLapse_contDiff scale).of_le (by simp)).comp_contMDiffAt ht
  have hp := ((profileSlope_contDiff scale).of_le (by simp)).comp_contMDiffAt ht
  have hD : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (denominator data prescribed function scale hscale) point :=
    contMDiffAt_const.add ((hl.pow 2).mul hr)
  have hDpos := denominator_pos data prescribed function scale hscale point
  have hroot := (Real.contDiffAt_sqrt (n := 1) hDpos.ne').comp_contMDiffAt hD
  have hresponse : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (fun other =>
      normSquareResponse (profileLapse scale) (height data prescribed function scale hscale other)
        (slopeNormSq data function other)) point := by
    simp only [normSquareResponse, logarithmicSlope_profileLapse]
    exact
      contMDiffAt_const.add (hp.mul (contMDiffAt_const.sub (hD.inv₀ hDpos.ne')))
  have hresponsePos := normSquareResponse_pos (profileLapse scale) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le) (height data prescribed function scale hscale point) (slopeNormSq data function point) (slopeNormSq_nonneg data function point)
  have hflux : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (fluxWeight data prescribed function scale hscale) point :=
    hl.div₀ hroot (Real.sqrt_pos.mpr hDpos).ne'
  refine ⟨?_, contMDiffAt_const.div₀ (hD.mul hresponse) (mul_pos hDpos hresponsePos).ne',
    ((hp.add contMDiffAt_const).div₀ hresponse hresponsePos.ne').mul (hflux.pow 2), hflux⟩
  exact (((Real.contDiff_exp (n := 1)).contDiffAt.comp_contMDiffAt
    (contMDiffAt_const.mul ht)).mul hl).mul hroot

theorem tensorEvaluation_contMDiffAt_one
    {tensor : IntrinsicTensorField M} {point : M}
    (htensor : ContMDiffAt (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) 1
      (fun other => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) other (tensor other)) point)
    {first second : SpatialVectorField M}
    (hfirst : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun other => TotalSpace.mk' SpatialPoint other (first other)) point)
    (hsecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun other => TotalSpace.mk' SpatialPoint other (second other)) point) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (fun other => tensor other (first other) (second other)) point := by
  have h := ContMDiffAt.clm_bundle_apply₂ (F₁ := SpatialPoint) (F₂ := SpatialPoint) htensor hfirst hsecond
  exact (contMDiffAt_totalSpace_iff.mp h).2

theorem slopeVector_contMDiffAt_one (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) {point : M}
    (hprescribed : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed point)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun other => TotalSpace.mk' SpatialPoint other
        (slopeVector data prescribed function scale hscale other)) point :=
  (scalar_fields_contMDiffAt_one data prescribed function scale hscale hprescribed hfunction).2.2.2.smul_section
    (data.gradient_contMDiffAt_one hfunction)

theorem scalar_fields_continuousAt_two (data : SmoothInitialData M)
    (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale) {point : M}
    (hprescribed : ContinuousAt prescribed point)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point) :
    ContinuousAt (height data prescribed function scale hscale) point ∧
    ContinuousAt (fluxWeight data prescribed function scale hscale) point ∧
    ContinuousAt (correction data prescribed function scale hscale) point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hgradient := data.gradient_contMDiffAt_one hfunction
  have hnorm : ContinuousAt (slopeNormSq data function) point :=
    (hgradient.inner_bundle hgradient).continuousAt
  have hheight : ContinuousAt (height data prescribed function scale hscale) point :=
    (profileHeight_contDiff (V := ℝ) scale hscale).continuous.continuousAt.comp
      (hprescribed.prodMk hnorm.sqrt)
  have hlapse := (profileLapse_contDiff scale).continuous.continuousAt.comp hheight
  have hslope := (profileSlope_contDiff scale).continuous.continuousAt.comp hheight
  have hdenominator : ContinuousAt (denominator data prescribed function scale hscale) point :=
    continuousAt_const.add ((hlapse.pow 2).mul hnorm)
  have hdenominatorPositive := denominator_pos data prescribed function scale hscale point
  have hflux : ContinuousAt (fluxWeight data prescribed function scale hscale) point :=
    hlapse.div hdenominator.sqrt (Real.sqrt_pos.mpr hdenominatorPositive).ne'
  have hresponse : ContinuousAt (fun other =>
      normSquareResponse (profileLapse scale) (height data prescribed function scale hscale other)
        (slopeNormSq data function other)) point := by
    simp only [normSquareResponse, logarithmicSlope_profileLapse]
    exact
      continuousAt_const.add (hslope.mul
        (continuousAt_const.sub (hdenominator.inv₀ hdenominatorPositive.ne')))
  have hresponsePositive := normSquareResponse_pos (profileLapse scale) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le) (height data prescribed function scale hscale point) (slopeNormSq data function point) (slopeNormSq_nonneg data function point)
  exact ⟨hheight, hflux,
    ((hslope.add continuousAt_const).div hresponse hresponsePositive.ne').mul (hflux.pow 2)⟩

theorem traceValue_continuousAt_two (data : SmoothInitialData M)
    (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale) {point : M}
    (hprescribed : ContinuousAt prescribed point)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point) :
    ContinuousAt (traceValue data prescribed function scale hscale) point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hgradient := data.gradient_contMDiffAt_one hfunction
  have hfields := scalar_fields_continuousAt_two data prescribed function scale hscale hprescribed hfunction
  have htensor : ContMDiffAt (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) 1
      (fun other => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
        other (data.secondFundamentalForm other)) point :=
    (data.tensor_smooth.contMDiffAt (x := point)).of_le (by simp)
  have hevaluation : ContinuousAt (fun other => data.secondFundamentalForm other
      (data.gradient function other) (data.gradient function other)) point := by
    have h := ContMDiffAt.clm_bundle_apply₂ (F₁ := SpatialPoint) (F₂ := SpatialPoint)
      htensor hgradient hgradient
    exact (contMDiffAt_totalSpace_iff.mp h).2.continuousAt
  have htrace := (data.intrinsicTrace_smoothAt
    (data.tensor_smooth.contMDiffAt (x := point))).continuousAt
  exact (htrace.add (hfields.2.1.mul (data.laplacian_continuousAt_two hfunction))).sub
    (hfields.2.2.mul (hevaluation.add (hfields.2.1.mul
      (data.hessianTensor_pairing_continuousAt_two_of_one_fields hfunction hgradient hgradient))))

end JSPPenrose.IntrinsicFixedProfileSecondMap
