module

public import JSPPenrose.CoupledSpatialCoefficient
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Joint smoothness of the actual coordinate flux follows from the scalar
implicit residual, including at a zero covector.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem contDiffAt_height_of_normSquare_equation
    (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height value normSq : X → ℝ) {point : X}
    (hvalue : ContDiffAt ℝ ∞ value point) (hnorm : ContDiffAt ℝ ∞ normSq point)
    (hnonnegative : ∀ᶠ other in 𝓝 point, 0 ≤ normSq other)
    (hequation : ∀ᶠ other in 𝓝 point,
      heightResidual lapse (normSq other) (height other) = value other) :
    ContDiffAt ℝ ∞ height point := by
  let parameter : X → ℝ × ℝ := fun other => (value other, normSq other)
  let base : (ℝ × ℝ) × ℝ := (parameter point, height point)
  have hparameter : ContDiffAt ℝ ∞ parameter point := hvalue.prodMk hnorm
  have hbasePositive : 0 < 1 + lapse base.2 ^ 2 * base.1.2 := by
    have hnonnegativePoint := hnonnegative.self_of_nhds
    dsimp only [base, parameter]
    positivity
  have hzero : normSquareResidual lapse base = 0 :=
    sub_eq_zero.mpr hequation.self_of_nhds
  have hvertical : fderiv ℝ (normSquareResidual lapse) base (0, 1) =
      normSquareResponse lapse (height point) (normSq point) / 4 := by
    simpa only [base, parameter, Prod.fst_zero, Prod.snd_zero, mul_one,
      mul_zero, add_zero, sub_zero] using
      fderiv_normSquareResidual_apply lapse hlapse hpositive base (0, 1) hbasePositive
  have hverticalNonzero : fderiv ℝ (normSquareResidual lapse) base (0, 1) ≠ 0 := by
    rw [hvertical]
    exact div_ne_zero (normSquareResponse_pos lapse hpositive hmonotone
      (height point) (normSq point) hnonnegative.self_of_nhds).ne' (by norm_num)
  obtain ⟨localHeight, neighborhood, ambientNeighborhood, hopen, hparameterPoint,
      _hambientOpen, _hbase, _hsubset, hsmooth, _hcenter, hlocalEquation,
      _hunique, _hderivative⟩ :=
    exists_smooth_implicit_height (normSquareResidual lapse) (normSquareDomain lapse)
      (normSquareDomain_isOpen lapse hlapse.continuous) (normSquareResidual_smooth lapse hlapse)
      base hbasePositive hverticalNonzero
  have hnearParameter : ∀ᶠ other in 𝓝 point, parameter other ∈ neighborhood :=
    hparameter.continuousAt.preimage_mem_nhds (hopen.mem_nhds hparameterPoint)
  have hequal : height =ᶠ[𝓝 point] localHeight ∘ parameter := by
    filter_upwards [hnearParameter, hnonnegative, hequation] with other hother hnormOther hheightOther
    have hlocal := (hlocalEquation (parameter other) hother).2
    rw [hzero] at hlocal
    have hlocalValue : heightResidual lapse (normSq other) (localHeight (parameter other)) =
        value other := sub_eq_zero.mp hlocal
    exact (heightResidual_strictMono lapse (fun time => (hpositive time).le) hmonotone
      hnormOther).injective (hheightOther.trans hlocalValue.symm)
  have hlocalSmooth : ContDiffAt ℝ ∞ localHeight (parameter point) :=
    (hsmooth (parameter point) hparameterPoint).contDiffAt (hopen.mem_nhds hparameterPoint)
  exact (hlocalSmooth.comp point hparameter).congr_of_eventuallyEq hequal

theorem contDiffAt_fluxWeight_of_normSquare_equation
    (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height value normSq : X → ℝ) {point : X}
    (hvalue : ContDiffAt ℝ ∞ value point) (hnorm : ContDiffAt ℝ ∞ normSq point)
    (hnonnegative : ∀ᶠ other in 𝓝 point, 0 ≤ normSq other)
    (hequation : ∀ᶠ other in 𝓝 point,
      heightResidual lapse (normSq other) (height other) = value other) :
    ContDiffAt ℝ ∞ (fun other => normSquareFluxWeight lapse (height other) (normSq other)) point := by
  have hheight := contDiffAt_height_of_normSquare_equation lapse hlapse hpositive hmonotone
    height value normSq hvalue hnorm hnonnegative hequation
  have hlapseHeight : ContDiffAt ℝ ∞ (fun other => lapse (height other)) point :=
    hlapse.contDiffAt.comp point hheight
  have hdenominator : ContDiffAt ℝ ∞ (fun other => 1 + lapse (height other) ^ 2 * normSq other) point :=
    contDiffAt_const.add ((hlapseHeight.pow 2).mul hnorm)
  have hdenominatorPositive : 0 < 1 + lapse (height point) ^ 2 * normSq point := by
    have hnonnegativePoint := hnonnegative.self_of_nhds
    positivity
  apply (hlapseHeight.div (hdenominator.sqrt hdenominatorPositive.ne')
    (Real.sqrt_pos.mpr hdenominatorPositive).ne').congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun _ => rfl

theorem rawCoordinateFluxWeight_contDiffAt (scale : ℝ) (hscale : 0 < scale)
    (matrix : X → CovariantTensor) (prescribed : X → ℝ) (covector : X → SpatialPoint)
    {point : X} (hmatrix : ContDiffAt ℝ ∞ matrix point)
    (hprescribed : ContDiffAt ℝ ∞ prescribed point) (hcovector : ContDiffAt ℝ ∞ covector point)
    (hnonnegative : ∀ᶠ other in 𝓝 point,
      0 ≤ inner ℝ (covector other) (Elliptic.matrixCLM (matrix other) (covector other))) :
    ContDiffAt ℝ ∞ (fun other =>
      rawCoordinateFluxWeight scale hscale (matrix other) (prescribed other) (covector other)) point := by
  let matrixMap : CovariantTensor →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.toContinuousLinearMap
  have haction : ContDiffAt ℝ ∞
      (fun other => Elliptic.matrixCLM (matrix other) (covector other)) point :=
    (matrixMap.contDiff.contDiffAt.comp point hmatrix).clm_apply hcovector
  have hnorm : ContDiffAt ℝ ∞ (fun other =>
      inner ℝ (covector other) (Elliptic.matrixCLM (matrix other) (covector other))) point :=
    hcovector.inner ℝ haction
  have hequation : ∀ᶠ other in 𝓝 point,
      heightResidual (profileLapse scale)
        (inner ℝ (covector other) (Elliptic.matrixCLM (matrix other) (covector other)))
        (rawCoordinateHeight scale hscale (matrix other) (prescribed other) (covector other)) =
          prescribed other := by
    filter_upwards [hnonnegative] with other hother
    have h := profileHeight_equation scale hscale
      (prescribed other, Real.sqrt (inner ℝ (covector other)
        (Elliptic.matrixCLM (matrix other) (covector other))))
    simpa only [rawCoordinateHeight, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hother] using h
  exact contDiffAt_fluxWeight_of_normSquare_equation (profileLapse scale)
    (profileLapse_contDiff scale) (profileLapse_pos scale) (profileLapse_monotone hscale.le)
    (fun other => rawCoordinateHeight scale hscale (matrix other) (prescribed other) (covector other))
    prescribed (fun other => inner ℝ (covector other)
      (Elliptic.matrixCLM (matrix other) (covector other)))
    hprescribed hnorm hnonnegative hequation

theorem metricViscousProfileFlux_contDiffOn (scale : ℝ) (hscale : 0 < scale)
    (matrix : SpatialPoint → CovariantTensor) (density prescribed : SpatialPoint → ℝ)
    (region : Set SpatialPoint) (hopen : IsOpen region)
    (hmatrix : ContDiffOn ℝ ∞ matrix region) (hdensity : ContDiffOn ℝ ∞ density region)
    (hprescribed : ContDiffOn ℝ ∞ prescribed region)
    (hpositive : ∀ point ∈ region, (matrix point).PosDef) (viscosity : ℝ) :
    ContDiffOn ℝ ∞ (fun pair : SpatialPoint × SpatialPoint =>
      metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame (matrix other))
        density prescribed viscosity pair.1 pair.2) (region ×ˢ univ) := by
  intro point hpoint
  have hfirst : ContDiffAt ℝ ∞ (Prod.fst : SpatialPoint × SpatialPoint → SpatialPoint) point :=
    contDiffAt_fst
  have hsecond : ContDiffAt ℝ ∞ (Prod.snd : SpatialPoint × SpatialPoint → SpatialPoint) point :=
    contDiffAt_snd
  have hmatrixAt : ContDiffAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint => matrix pair.1) point :=
    ((hmatrix point.1 hpoint.1).contDiffAt (hopen.mem_nhds hpoint.1)).comp point hfirst
  have hdensityAt : ContDiffAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint => density pair.1) point :=
    ((hdensity point.1 hpoint.1).contDiffAt (hopen.mem_nhds hpoint.1)).comp point hfirst
  have hprescribedAt : ContDiffAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint => prescribed pair.1) point :=
    ((hprescribed point.1 hpoint.1).contDiffAt (hopen.mem_nhds hpoint.1)).comp point hfirst
  have hnear : ∀ᶠ pair : SpatialPoint × SpatialPoint in 𝓝 point, pair.1 ∈ region :=
    continuous_fst.continuousAt.preimage_mem_nhds (hopen.mem_nhds hpoint.1)
  have hnonnegative : ∀ᶠ pair : SpatialPoint × SpatialPoint in 𝓝 point,
      0 ≤ inner ℝ pair.2 (Elliptic.matrixCLM (matrix pair.1) pair.2) := by
    filter_upwards [hnear] with pair hpair
    rw [← positiveMatrixFrame_norm_sq (matrix pair.1) (hpositive pair.1 hpair).posSemidef]
    positivity
  have hweight := rawCoordinateFluxWeight_contDiffAt scale hscale
    (fun pair : SpatialPoint × SpatialPoint => matrix pair.1)
    (fun pair => prescribed pair.1) Prod.snd hmatrixAt hprescribedAt hsecond hnonnegative
  let matrixMap : CovariantTensor →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.toContinuousLinearMap
  have haction : ContDiffAt ℝ ∞
      (fun pair : SpatialPoint × SpatialPoint => Elliptic.matrixCLM (matrix pair.1) pair.2) point :=
    (matrixMap.contDiff.contDiffAt.comp point hmatrixAt).clm_apply hsecond
  have hequal : (fun pair : SpatialPoint × SpatialPoint =>
      metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame (matrix other))
        density prescribed viscosity pair.1 pair.2) =ᶠ[𝓝 point]
      (fun pair => density pair.1 •
        ((rawCoordinateFluxWeight scale hscale (matrix pair.1) (prescribed pair.1) pair.2 + viscosity) •
          Elliptic.matrixCLM (matrix pair.1) pair.2)) := by
    filter_upwards [hnear] with pair hpair
    exact positiveMatrix_viscous_flux_eq scale hscale matrix density prescribed viscosity
      pair.1 pair.2 (hpositive pair.1 hpair)
  exact ((hdensityAt.smul ((hweight.add contDiffAt_const).smul haction)).congr_of_eventuallyEq
    hequal).contDiffWithinAt

open scoped BigOperators

theorem rawCoordinateSource_contDiffAt (scale : ℝ) (hscale : 0 < scale)
    (matrix tensor : X → CovariantTensor) (prescribed : X → ℝ)
    (prescribedGradient covector : X → SpatialPoint) {point : X}
    (hmatrix : ContDiffAt ℝ ∞ matrix point) (htensor : ContDiffAt ℝ ∞ tensor point)
    (hprescribed : ContDiffAt ℝ ∞ prescribed point)
    (hprescribedGradient : ContDiffAt ℝ ∞ prescribedGradient point)
    (hcovector : ContDiffAt ℝ ∞ covector point)
    (hnonnegative : ∀ᶠ other in 𝓝 point,
      0 ≤ inner ℝ (covector other) (Elliptic.matrixCLM (matrix other) (covector other))) :
    ContDiffAt ℝ ∞ (fun other => rawCoordinateSource scale hscale
      (matrix other) (tensor other) (prescribed other) (prescribedGradient other) (covector other)) point := by
  let height := fun other => rawCoordinateHeight scale hscale
    (matrix other) (prescribed other) (covector other)
  let normSq := fun other => inner ℝ (covector other)
    (Elliptic.matrixCLM (matrix other) (covector other))
  let matrixMap : CovariantTensor →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.toContinuousLinearMap
  have hraised : ContDiffAt ℝ ∞
      (fun other => Elliptic.matrixCLM (matrix other) (covector other)) point :=
    (matrixMap.contDiff.contDiffAt.comp point hmatrix).clm_apply hcovector
  have hnorm : ContDiffAt ℝ ∞ normSq point := hcovector.inner ℝ hraised
  have hequation : ∀ᶠ other in 𝓝 point,
      heightResidual (profileLapse scale) (normSq other) (height other) = prescribed other := by
    filter_upwards [hnonnegative] with other hother
    have h := profileHeight_equation scale hscale (prescribed other, Real.sqrt (normSq other))
    simpa only [height, normSq, rawCoordinateHeight, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hother] using h
  have hheight : ContDiffAt ℝ ∞ height point :=
    contDiffAt_height_of_normSquare_equation (profileLapse scale)
      (profileLapse_contDiff scale) (profileLapse_pos scale) (profileLapse_monotone hscale.le)
      height prescribed normSq hprescribed hnorm hnonnegative hequation
  have hweight := rawCoordinateFluxWeight_contDiffAt scale hscale matrix prescribed covector
    hmatrix hprescribed hcovector hnonnegative
  have hlapse : ContDiffAt ℝ ∞ (fun other => profileLapse scale (height other)) point :=
    (profileLapse_contDiff scale).contDiffAt.comp point hheight
  have hslope : ContDiffAt ℝ ∞
      (fun other => logarithmicSlope (profileLapse scale) (height other)) point := by
    simpa only [logarithmicSlope_profileLapse, Function.comp_def] using
      (profileSlope_contDiff scale).contDiffAt.comp point hheight
  have hdenominator : ContDiffAt ℝ ∞
      (fun other => 1 + profileLapse scale (height other) ^ 2 * normSq other) point :=
    contDiffAt_const.add ((hlapse.pow 2).mul hnorm)
  have hdenominatorPositive : 0 < 1 + profileLapse scale (height point) ^ 2 * normSq point := by
    have hnonnegativePoint := hnonnegative.self_of_nhds
    change 0 ≤ normSq point at hnonnegativePoint
    positivity
  have hresponse : ContDiffAt ℝ ∞
      (fun other => normSquareResponse (profileLapse scale) (height other) (normSq other)) point := by
    simpa only [normSquareResponse, Pi.inv_apply] using
      contDiffAt_const.add (hslope.mul (contDiffAt_const.sub
        (hdenominator.inv hdenominatorPositive.ne')))
  have hresponsePositive : 0 < normSquareResponse (profileLapse scale) (height point) (normSq point) :=
    normSquareResponse_pos (profileLapse scale) (profileLapse_pos scale)
      (profileLapse_monotone hscale.le) (height point) (normSq point) hnonnegative.self_of_nhds
  have hfactor : ContDiffAt ℝ ∞ (fun other =>
      ((logarithmicSlope (profileLapse scale) (height other) + 4) /
        normSquareResponse (profileLapse scale) (height other) (normSq other)) *
          rawCoordinateFluxWeight scale hscale (matrix other) (prescribed other) (covector other) ^ 2) point :=
    ((hslope.add contDiffAt_const).div hresponse hresponsePositive.ne').mul (hweight.pow 2)
  have hprincipal (row column : SpatialIndex) : ContDiffAt ℝ ∞ (fun other =>
      rawCoordinatePrincipal scale hscale (matrix other) (prescribed other) (covector other) row column) point := by
    have hmatrixEntry := (tensorEntryMap row column).contDiff.contDiffAt.comp point hmatrix
    have hrow := (contDiffAt_piLp 2).mp hraised row
    have hcolumn := (contDiffAt_piLp 2).mp hraised column
    apply (hmatrixEntry.sub (hfactor.mul (hrow.mul hcolumn))).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun _ => by rfl
  have htrace : ContDiffAt ℝ ∞ (fun other => ∑ row : SpatialIndex, ∑ column : SpatialIndex,
      rawCoordinatePrincipal scale hscale (matrix other) (prescribed other) (covector other) row column *
        tensor other row column) point := by
    apply ContDiffAt.sum
    intro row _
    apply ContDiffAt.sum
    intro column _
    have htensorEntry := (tensorEntryMap row column).contDiff.contDiffAt.comp point htensor
    exact (hprincipal row column).mul htensorEntry
  have haxial : ContDiffAt ℝ ∞ (fun other =>
      normSquareAxialCoefficient (profileLapse scale) (height other) (normSq other)) point := by
    apply (contDiffAt_const.div (hdenominator.mul hresponse)
      (mul_pos hdenominatorPositive hresponsePositive).ne').congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun _ => rfl
  have hpairing : ContDiffAt ℝ ∞ (fun other => inner ℝ (prescribedGradient other)
      (Elliptic.matrixCLM (matrix other) (covector other))) point :=
    hprescribedGradient.inner ℝ hraised
  simpa only [rawCoordinateSource, height, normSq] using
    htrace.sub (((hweight.mul hslope).mul haxial).mul hpairing)

theorem metricProfileSource_contDiffOn (scale : ℝ) (hscale : 0 < scale)
    (matrix tensor : SpatialPoint → CovariantTensor) (density prescribed : SpatialPoint → ℝ)
    (prescribedGradient : SpatialPoint → SpatialPoint)
    (region : Set SpatialPoint) (hopen : IsOpen region)
    (hmatrix : ContDiffOn ℝ ∞ matrix region) (htensor : ContDiffOn ℝ ∞ tensor region)
    (hdensity : ContDiffOn ℝ ∞ density region) (hprescribed : ContDiffOn ℝ ∞ prescribed region)
    (hprescribedGradient : ContDiffOn ℝ ∞ prescribedGradient region)
    (hpositive : ∀ point ∈ region, (matrix point).PosDef) :
    ContDiffOn ℝ ∞ (fun pair : SpatialPoint × SpatialPoint =>
      metricProfileSource scale hscale (fun other => positiveMatrixFrame (matrix other))
        density prescribed (fun other => CoordinateInitialData.matrixForm (tensor other))
        prescribedGradient pair.1 pair.2) (region ×ˢ univ) := by
  intro point hpoint
  have hfirst : ContDiffAt ℝ ∞ (Prod.fst : SpatialPoint × SpatialPoint → SpatialPoint) point :=
    contDiffAt_fst
  have hsecond : ContDiffAt ℝ ∞ (Prod.snd : SpatialPoint × SpatialPoint → SpatialPoint) point :=
    contDiffAt_snd
  have hmatrixAt : ContDiffAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint => matrix pair.1) point :=
    ((hmatrix point.1 hpoint.1).contDiffAt (hopen.mem_nhds hpoint.1)).comp point hfirst
  have htensorAt : ContDiffAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint => tensor pair.1) point :=
    ((htensor point.1 hpoint.1).contDiffAt (hopen.mem_nhds hpoint.1)).comp point hfirst
  have hdensityAt : ContDiffAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint => density pair.1) point :=
    ((hdensity point.1 hpoint.1).contDiffAt (hopen.mem_nhds hpoint.1)).comp point hfirst
  have hprescribedAt : ContDiffAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint => prescribed pair.1) point :=
    ((hprescribed point.1 hpoint.1).contDiffAt (hopen.mem_nhds hpoint.1)).comp point hfirst
  have hgradientAt : ContDiffAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint => prescribedGradient pair.1) point :=
    ((hprescribedGradient point.1 hpoint.1).contDiffAt (hopen.mem_nhds hpoint.1)).comp point hfirst
  have hnear : ∀ᶠ pair : SpatialPoint × SpatialPoint in 𝓝 point, pair.1 ∈ region :=
    continuous_fst.continuousAt.preimage_mem_nhds (hopen.mem_nhds hpoint.1)
  have hnonnegative : ∀ᶠ pair : SpatialPoint × SpatialPoint in 𝓝 point,
      0 ≤ inner ℝ pair.2 (Elliptic.matrixCLM (matrix pair.1) pair.2) := by
    filter_upwards [hnear] with pair hpair
    rw [← positiveMatrixFrame_norm_sq (matrix pair.1) (hpositive pair.1 hpair).posSemidef]
    positivity
  have hsource := rawCoordinateSource_contDiffAt scale hscale
    (fun pair : SpatialPoint × SpatialPoint => matrix pair.1)
    (fun pair => tensor pair.1) (fun pair => prescribed pair.1)
    (fun pair => prescribedGradient pair.1) Prod.snd
    hmatrixAt htensorAt hprescribedAt hgradientAt hsecond hnonnegative
  have hequal : (fun pair : SpatialPoint × SpatialPoint =>
      metricProfileSource scale hscale (fun other => positiveMatrixFrame (matrix other))
        density prescribed (fun other => CoordinateInitialData.matrixForm (tensor other))
        prescribedGradient pair.1 pair.2) =ᶠ[𝓝 point]
      (fun pair => density pair.1 * rawCoordinateSource scale hscale
        (matrix pair.1) (tensor pair.1) (prescribed pair.1) (prescribedGradient pair.1) pair.2) := by
    filter_upwards [hnear] with pair hpair
    exact frame_raw_source scale hscale (matrix pair.1) (tensor pair.1)
      (hpositive pair.1 hpair) (density pair.1) (prescribed pair.1) (prescribedGradient pair.1) pair.2
  exact ((hdensityAt.mul hsource).congr_of_eventuallyEq hequal).contDiffWithinAt

theorem metricProfileSource_gradient_contDiffOn (scale : ℝ) (hscale : 0 < scale)
    (matrix tensor : SpatialPoint → CovariantTensor) (density prescribed : SpatialPoint → ℝ)
    (region : Set SpatialPoint) (hopen : IsOpen region)
    (hmatrix : ContDiffOn ℝ ∞ matrix region) (htensor : ContDiffOn ℝ ∞ tensor region)
    (hdensity : ContDiffOn ℝ ∞ density region) (hprescribed : ContDiffOn ℝ ∞ prescribed region)
    (hpositive : ∀ point ∈ region, (matrix point).PosDef) :
    ContDiffOn ℝ ∞ (fun pair : SpatialPoint × SpatialPoint =>
      metricProfileSource scale hscale (fun other => positiveMatrixFrame (matrix other))
        density prescribed (fun other => CoordinateInitialData.matrixForm (tensor other))
        (gradient prescribed) pair.1 pair.2) (region ×ˢ univ) := by
  apply metricProfileSource_contDiffOn scale hscale matrix tensor density prescribed
    (gradient prescribed) region hopen hmatrix htensor hdensity hprescribed _ hpositive
  intro point hpoint
  have hgradient : ContDiffAt ℝ ∞ (gradient prescribed) point := by
    change ContDiffAt ℝ ∞
      (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ prescribed other)) point
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      point (((hprescribed point hpoint).contDiffAt (hopen.mem_nhds hpoint)).fderiv_right (by simp))
  exact hgradient.contDiffWithinAt

theorem metricProfileSource_firstJet_contDiffOn (scale : ℝ) (hscale : 0 < scale)
    (matrix tensor : SpatialPoint → CovariantTensor) (density prescribed : SpatialPoint → ℝ)
    (region : Set SpatialPoint) (hopen : IsOpen region)
    (hmatrix : ContDiffOn ℝ ∞ matrix region) (htensor : ContDiffOn ℝ ∞ tensor region)
    (hdensity : ContDiffOn ℝ ∞ density region) (hprescribed : ContDiffOn ℝ ∞ prescribed region)
    (hpositive : ∀ point ∈ region, (matrix point).PosDef) (capillarity : ℝ) :
    ContDiffOn ℝ ∞ (fun jet : SpatialPoint × (ℝ × SpatialPoint) =>
      metricProfileSource scale hscale (fun other => positiveMatrixFrame (matrix other))
        density prescribed (fun other => CoordinateInitialData.matrixForm (tensor other))
        (gradient prescribed) jet.1 jet.2.2 - capillarity * density jet.1 * jet.2.1)
      (region ×ˢ univ) := by
  have hsource := metricProfileSource_gradient_contDiffOn scale hscale matrix tensor density prescribed
    region hopen hmatrix htensor hdensity hprescribed hpositive
  have hsourceJet : ContDiffOn ℝ ∞ (fun jet : SpatialPoint × (ℝ × SpatialPoint) =>
      metricProfileSource scale hscale (fun other => positiveMatrixFrame (matrix other))
        density prescribed (fun other => CoordinateInitialData.matrixForm (tensor other))
        (gradient prescribed) jet.1 jet.2.2) (region ×ˢ univ) :=
    hsource.comp (contDiffOn_fst.prodMk contDiffOn_snd.snd)
      (fun jet hjet => show (jet.1, jet.2.2) ∈ region ×ˢ univ from ⟨hjet.1, mem_univ _⟩)
  have hdensityJet : ContDiffOn ℝ ∞ (fun jet : SpatialPoint × (ℝ × SpatialPoint) =>
      density jet.1) (region ×ˢ univ) :=
    hdensity.comp contDiffOn_fst (fun jet hjet => show jet.1 ∈ region from hjet.1)
  simpa only [Function.comp_apply] using
    hsourceJet.sub ((contDiffOn_const.mul hdensityJet).mul contDiffOn_snd.fst)


end

end JSPPenrose.CoupledWarp
