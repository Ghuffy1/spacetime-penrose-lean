module

public import JSPPenrose.CoupledSpatialFluxSmooth
public import JSPPenrose.ReflectedTangentialCoefficient

/-! The actual profile flux is smooth from the upper side, including at zero slope. -/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem contDiffWithinAt_height_of_normSquare_equation
    (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height value normSq : X → ℝ) {region : Set X} {point : X} (hpoint : point ∈ region)
    (hvalue : ContDiffWithinAt ℝ ∞ value region point)
    (hnorm : ContDiffWithinAt ℝ ∞ normSq region point)
    (hnonnegative : ∀ᶠ other in 𝓝[region] point, 0 ≤ normSq other)
    (hequation : ∀ᶠ other in 𝓝[region] point,
      heightResidual lapse (normSq other) (height other) = value other) :
    ContDiffWithinAt ℝ ∞ height region point := by
  let parameter : X → ℝ × ℝ := fun other => (value other, normSq other)
  let base : (ℝ × ℝ) × ℝ := (parameter point, height point)
  have hparameter : ContDiffWithinAt ℝ ∞ parameter region point := hvalue.prodMk hnorm
  have hbasePositive : 0 < 1 + lapse base.2 ^ 2 * base.1.2 := by
    have hnonnegativePoint := hnonnegative.self_of_nhdsWithin hpoint
    dsimp only [base, parameter]
    positivity
  have hzero : normSquareResidual lapse base = 0 :=
    sub_eq_zero.mpr (hequation.self_of_nhdsWithin hpoint)
  have hvertical : fderiv ℝ (normSquareResidual lapse) base (0, 1) =
      normSquareResponse lapse (height point) (normSq point) / 4 := by
    simpa only [base, parameter, Prod.fst_zero, Prod.snd_zero, mul_one,
      mul_zero, add_zero, sub_zero] using!
      fderiv_normSquareResidual_apply lapse hlapse hpositive base (0, 1) hbasePositive
  have hverticalNonzero : fderiv ℝ (normSquareResidual lapse) base (0, 1) ≠ 0 := by
    rw [hvertical]
    exact div_ne_zero (normSquareResponse_pos lapse hpositive hmonotone
      (height point) (normSq point) (hnonnegative.self_of_nhdsWithin hpoint)).ne' (by norm_num)
  obtain ⟨localHeight, neighborhood, ambientNeighborhood, hopen, hparameterPoint,
      _hambientOpen, _hbase, _hsubset, hsmooth, _hcenter, hlocalEquation,
      _hunique, _hderivative⟩ :=
    exists_smooth_implicit_height (normSquareResidual lapse) (normSquareDomain lapse)
      (normSquareDomain_isOpen lapse hlapse.continuous) (normSquareResidual_smooth lapse hlapse)
      base hbasePositive hverticalNonzero
  have hnearParameter : ∀ᶠ other in 𝓝[region] point, parameter other ∈ neighborhood :=
    hparameter.continuousWithinAt.preimage_mem_nhdsWithin (hopen.mem_nhds hparameterPoint)
  have hequal : height =ᶠ[𝓝[region] point] localHeight ∘ parameter := by
    filter_upwards [hnearParameter, hnonnegative, hequation] with other hother hnormOther hheightOther
    have hlocal := (hlocalEquation (parameter other) hother).2
    rw [hzero] at hlocal
    have hlocalValue : heightResidual lapse (normSq other) (localHeight (parameter other)) =
        value other := sub_eq_zero.mp hlocal
    exact (heightResidual_strictMono lapse (fun time => (hpositive time).le) hmonotone
      hnormOther).injective (hheightOther.trans hlocalValue.symm)
  have hlocalSmooth : ContDiffAt ℝ ∞ localHeight (parameter point) :=
    (hsmooth (parameter point) hparameterPoint).contDiffAt (hopen.mem_nhds hparameterPoint)
  exact (hlocalSmooth.comp_contDiffWithinAt point hparameter).congr_of_eventuallyEq_of_mem hequal hpoint

theorem contDiffWithinAt_fluxWeight_of_normSquare_equation
    (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height value normSq : X → ℝ) {region : Set X} {point : X} (hpoint : point ∈ region)
    (hvalue : ContDiffWithinAt ℝ ∞ value region point)
    (hnorm : ContDiffWithinAt ℝ ∞ normSq region point)
    (hnonnegative : ∀ᶠ other in 𝓝[region] point, 0 ≤ normSq other)
    (hequation : ∀ᶠ other in 𝓝[region] point,
      heightResidual lapse (normSq other) (height other) = value other) :
    ContDiffWithinAt ℝ ∞
      (fun other => normSquareFluxWeight lapse (height other) (normSq other)) region point := by
  have hheight := contDiffWithinAt_height_of_normSquare_equation lapse hlapse hpositive hmonotone
    height value normSq hpoint hvalue hnorm hnonnegative hequation
  have hlapseHeight : ContDiffWithinAt ℝ ∞ (fun other => lapse (height other)) region point :=
    hlapse.contDiffAt.comp_contDiffWithinAt point hheight
  have hdenominator : ContDiffWithinAt ℝ ∞
      (fun other => 1 + lapse (height other) ^ 2 * normSq other) region point :=
    contDiffWithinAt_const.add ((hlapseHeight.pow 2).mul hnorm)
  have hdenominatorPositive : 0 < 1 + lapse (height point) ^ 2 * normSq point := by
    have hnonnegativePoint := hnonnegative.self_of_nhdsWithin hpoint
    positivity
  simpa only [normSquareFluxWeight, Pi.div_apply] using!
    hlapseHeight.div (hdenominator.sqrt hdenominatorPositive.ne')
      (Real.sqrt_pos.mpr hdenominatorPositive).ne'

theorem rawCoordinateFluxWeight_contDiffWithinAt (scale : ℝ) (hscale : 0 < scale)
    (matrix : X → CovariantTensor) (prescribed : X → ℝ) (covector : X → SpatialPoint)
    {region : Set X} {point : X} (hpoint : point ∈ region)
    (hmatrix : ContDiffWithinAt ℝ ∞ matrix region point)
    (hprescribed : ContDiffWithinAt ℝ ∞ prescribed region point)
    (hcovector : ContDiffWithinAt ℝ ∞ covector region point)
    (hnonnegative : ∀ᶠ other in 𝓝[region] point,
      0 ≤ inner ℝ (covector other) (Elliptic.matrixCLM (matrix other) (covector other))) :
    ContDiffWithinAt ℝ ∞ (fun other =>
      rawCoordinateFluxWeight scale hscale (matrix other) (prescribed other) (covector other)) region point := by
  let matrixMap : CovariantTensor →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.toContinuousLinearMap
  have haction : ContDiffWithinAt ℝ ∞
      (fun other => Elliptic.matrixCLM (matrix other) (covector other)) region point :=
    (matrixMap.contDiff.contDiffAt.comp_contDiffWithinAt point hmatrix).clm_apply hcovector
  have hnorm : ContDiffWithinAt ℝ ∞
      (fun other => inner ℝ (covector other) (Elliptic.matrixCLM (matrix other) (covector other))) region point :=
    hcovector.inner ℝ haction
  have hequation : ∀ᶠ other in 𝓝[region] point,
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
  exact contDiffWithinAt_fluxWeight_of_normSquare_equation (profileLapse scale)
    (profileLapse_contDiff scale) (profileLapse_pos scale) (profileLapse_monotone hscale.le)
    (fun other => rawCoordinateHeight scale hscale (matrix other) (prescribed other) (covector other))
    prescribed (fun other => inner ℝ (covector other)
      (Elliptic.matrixCLM (matrix other) (covector other)))
    hpoint hprescribed hnorm hnonnegative hequation

theorem metricViscousProfileFlux_contDiffWithinAt (normal : SpatialIndex)
    (scale : ℝ) (hscale : 0 < scale) (matrix : TensorField)
    (density prescribed : SpatialPoint → ℝ) (viscosity : ℝ)
    {point : SpatialPoint} (hpoint : point ∈ NeumannReflection.closedUpperHalfSpace normal)
    (hmatrix : ContDiffWithinAt ℝ ∞ matrix (NeumannReflection.closedUpperHalfSpace normal) point)
    (hdensity : ContDiffWithinAt ℝ ∞ density (NeumannReflection.closedUpperHalfSpace normal) point)
    (hprescribed : ContDiffWithinAt ℝ ∞ prescribed (NeumannReflection.closedUpperHalfSpace normal) point)
    (hpositive : ∀ᶠ other in 𝓝[NeumannReflection.closedUpperHalfSpace normal] point,
      (matrix other).PosDef) (slope : SpatialPoint) :
    ContDiffWithinAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint =>
      metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame (matrix other))
        density prescribed viscosity pair.1 pair.2)
      (NeumannReflection.closedUpperHalfSpace normal ×ˢ univ) (point, slope) := by
  let half := NeumannReflection.closedUpperHalfSpace normal
  let product := half ×ˢ (univ : Set SpatialPoint)
  have hmatrixPair : ContDiffWithinAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint => matrix pair.1)
      product (point, slope) := hmatrix.comp (point, slope) contDiffWithinAt_fst (fun _ hp => hp.1)
  have hdensityPair : ContDiffWithinAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint => density pair.1)
      product (point, slope) := hdensity.comp (point, slope) contDiffWithinAt_fst (fun _ hp => hp.1)
  have hprescribedPair : ContDiffWithinAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint => prescribed pair.1)
      product (point, slope) := hprescribed.comp (point, slope) contDiffWithinAt_fst (fun _ hp => hp.1)
  have hslope : ContDiffWithinAt ℝ ∞ (Prod.snd : SpatialPoint × SpatialPoint → SpatialPoint)
      product (point, slope) := contDiffWithinAt_snd
  have hnearPositive : ∀ᶠ pair : SpatialPoint × SpatialPoint in 𝓝[product] (point, slope),
      (matrix pair.1).PosDef :=
    ((show ContinuousWithinAt Prod.fst product (point, slope) from continuousWithinAt_fst).tendsto_nhdsWithin (show MapsTo Prod.fst product half from fun _ hp => hp.1)).eventually hpositive
  have hnonnegative : ∀ᶠ pair : SpatialPoint × SpatialPoint in 𝓝[product] (point, slope),
      0 ≤ inner ℝ pair.2 (Elliptic.matrixCLM (matrix pair.1) pair.2) := by
    filter_upwards [hnearPositive] with pair hp
    rw [← positiveMatrixFrame_norm_sq (matrix pair.1) hp.posSemidef]
    positivity
  have hweight := rawCoordinateFluxWeight_contDiffWithinAt scale hscale
    (fun pair : SpatialPoint × SpatialPoint => matrix pair.1) (fun pair => prescribed pair.1)
    Prod.snd (show (point, slope) ∈ product from ⟨hpoint, mem_univ _⟩)
    hmatrixPair hprescribedPair hslope hnonnegative
  let matrixMap : CovariantTensor →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.toContinuousLinearMap
  have haction : ContDiffWithinAt ℝ ∞
      (fun pair : SpatialPoint × SpatialPoint => Elliptic.matrixCLM (matrix pair.1) pair.2)
      product (point, slope) :=
    (matrixMap.contDiff.contDiffAt.comp_contDiffWithinAt (point, slope) hmatrixPair).clm_apply hslope
  have hequal : (fun pair : SpatialPoint × SpatialPoint =>
      metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame (matrix other))
        density prescribed viscosity pair.1 pair.2) =ᶠ[𝓝[product] (point, slope)]
      (fun pair => density pair.1 •
        ((rawCoordinateFluxWeight scale hscale (matrix pair.1) (prescribed pair.1) pair.2 + viscosity) •
          Elliptic.matrixCLM (matrix pair.1) pair.2)) := by
    filter_upwards [hnearPositive] with pair hp
    exact positiveMatrix_viscous_flux_eq scale hscale matrix density prescribed viscosity pair.1 pair.2 hp
  exact (hdensityPair.smul ((hweight.add contDiffWithinAt_const).smul haction)).congr_of_eventuallyEq_of_mem
    hequal ⟨hpoint, mem_univ _⟩

open scoped BigOperators

theorem rawCoordinateSource_contDiffWithinAt (scale : ℝ) (hscale : 0 < scale)
    (matrix tensor : X → CovariantTensor) (prescribed : X → ℝ)
    (prescribedGradient covector : X → SpatialPoint) {region : Set X} {point : X}
    (hpoint : point ∈ region)
    (hmatrix : ContDiffWithinAt ℝ ∞ matrix region point) (htensor : ContDiffWithinAt ℝ ∞ tensor region point)
    (hprescribed : ContDiffWithinAt ℝ ∞ prescribed region point)
    (hprescribedGradient : ContDiffWithinAt ℝ ∞ prescribedGradient region point)
    (hcovector : ContDiffWithinAt ℝ ∞ covector region point)
    (hnonnegative : ∀ᶠ other in 𝓝[region] point,
      0 ≤ inner ℝ (covector other) (Elliptic.matrixCLM (matrix other) (covector other))) :
    ContDiffWithinAt ℝ ∞ (fun other => rawCoordinateSource scale hscale
      (matrix other) (tensor other) (prescribed other) (prescribedGradient other) (covector other)) region point := by
  let height := fun other => rawCoordinateHeight scale hscale
    (matrix other) (prescribed other) (covector other)
  let normSq := fun other => inner ℝ (covector other)
    (Elliptic.matrixCLM (matrix other) (covector other))
  let matrixMap : CovariantTensor →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.toContinuousLinearMap
  have hraised : ContDiffWithinAt ℝ ∞
      (fun other => Elliptic.matrixCLM (matrix other) (covector other)) region point :=
    (matrixMap.contDiff.contDiffAt.comp_contDiffWithinAt point hmatrix).clm_apply hcovector
  have hnorm : ContDiffWithinAt ℝ ∞ normSq region point := hcovector.inner ℝ hraised
  have hequation : ∀ᶠ other in 𝓝[region] point,
      heightResidual (profileLapse scale) (normSq other) (height other) = prescribed other := by
    filter_upwards [hnonnegative] with other hother
    have h := profileHeight_equation scale hscale (prescribed other, Real.sqrt (normSq other))
    simpa only [height, normSq, rawCoordinateHeight, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hother] using h
  have hheight : ContDiffWithinAt ℝ ∞ height region point :=
    contDiffWithinAt_height_of_normSquare_equation (profileLapse scale)
      (profileLapse_contDiff scale) (profileLapse_pos scale) (profileLapse_monotone hscale.le)
      height prescribed normSq hpoint hprescribed hnorm hnonnegative hequation
  have hweight := rawCoordinateFluxWeight_contDiffWithinAt scale hscale matrix prescribed covector
    hpoint hmatrix hprescribed hcovector hnonnegative
  have hlapse : ContDiffWithinAt ℝ ∞ (fun other => profileLapse scale (height other)) region point :=
    (profileLapse_contDiff scale).contDiffAt.comp_contDiffWithinAt point hheight
  have hslope : ContDiffWithinAt ℝ ∞
      (fun other => logarithmicSlope (profileLapse scale) (height other)) region point := by
    simpa only [logarithmicSlope_profileLapse] using!
      (profileSlope_contDiff scale).contDiffAt.comp_contDiffWithinAt point hheight
  have hdenominator : ContDiffWithinAt ℝ ∞
      (fun other => 1 + profileLapse scale (height other) ^ 2 * normSq other) region point :=
    contDiffWithinAt_const.add ((hlapse.pow 2).mul hnorm)
  have hdenominatorPositive : 0 < 1 + profileLapse scale (height point) ^ 2 * normSq point := by
    have hnonnegativePoint := (hnonnegative.self_of_nhdsWithin hpoint)
    change 0 ≤ normSq point at hnonnegativePoint
    positivity
  have hresponse : ContDiffWithinAt ℝ ∞
      (fun other => normSquareResponse (profileLapse scale) (height other) (normSq other)) region point := by
    simpa only [normSquareResponse] using!
      contDiffWithinAt_const.add (hslope.mul (contDiffWithinAt_const.sub
        (hdenominator.inv hdenominatorPositive.ne')))
  have hresponsePositive : 0 < normSquareResponse (profileLapse scale) (height point) (normSq point) :=
    normSquareResponse_pos (profileLapse scale) (profileLapse_pos scale)
      (profileLapse_monotone hscale.le) (height point) (normSq point) (hnonnegative.self_of_nhdsWithin hpoint)
  have hfactor : ContDiffWithinAt ℝ ∞ (fun other =>
      ((logarithmicSlope (profileLapse scale) (height other) + 4) /
        normSquareResponse (profileLapse scale) (height other) (normSq other)) *
          rawCoordinateFluxWeight scale hscale (matrix other) (prescribed other) (covector other) ^ 2) region point :=
    ((hslope.add contDiffWithinAt_const).div hresponse hresponsePositive.ne').mul (hweight.pow 2)
  have hprincipal (row column : SpatialIndex) : ContDiffWithinAt ℝ ∞ (fun other =>
      rawCoordinatePrincipal scale hscale (matrix other) (prescribed other) (covector other) row column) region point := by
    have hmatrixEntry := (tensorEntryMap row column).contDiff.contDiffAt.comp_contDiffWithinAt point hmatrix
    have hrow := (contDiffWithinAt_piLp 2).mp hraised row
    have hcolumn := (contDiffWithinAt_piLp 2).mp hraised column
    simpa only [rawCoordinatePrincipal, height, normSq,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] using!
        hmatrixEntry.sub (hfactor.mul (hrow.mul hcolumn))
  have htrace : ContDiffWithinAt ℝ ∞ (fun other => ∑ row : SpatialIndex, ∑ column : SpatialIndex,
      rawCoordinatePrincipal scale hscale (matrix other) (prescribed other) (covector other) row column *
        tensor other row column) region point := by
    apply ContDiffWithinAt.sum
    intro row _
    apply ContDiffWithinAt.sum
    intro column _
    have htensorEntry := (tensorEntryMap row column).contDiff.contDiffAt.comp_contDiffWithinAt point htensor
    exact (hprincipal row column).mul htensorEntry
  have haxial : ContDiffWithinAt ℝ ∞ (fun other =>
      normSquareAxialCoefficient (profileLapse scale) (height other) (normSq other)) region point := by
    simpa only [normSquareAxialCoefficient] using!
      contDiffWithinAt_const.div (hdenominator.mul hresponse)
        (mul_pos hdenominatorPositive hresponsePositive).ne'
  have hpairing : ContDiffWithinAt ℝ ∞ (fun other => inner ℝ (prescribedGradient other)
      (Elliptic.matrixCLM (matrix other) (covector other))) region point :=
    hprescribedGradient.inner ℝ hraised
  simpa only [rawCoordinateSource, height, normSq] using!
    htrace.sub (((hweight.mul hslope).mul haxial).mul hpairing)


theorem metricProfileSource_contDiffWithinAt (normal : SpatialIndex)
    (scale : ℝ) (hscale : 0 < scale) (matrix tensor : TensorField)
    (density prescribed : SpatialPoint → ℝ) (prescribedGradient : SpatialPoint → SpatialPoint)
    {point : SpatialPoint} (hpoint : point ∈ NeumannReflection.closedUpperHalfSpace normal)
    (hmatrix : ContDiffWithinAt ℝ ∞ matrix (NeumannReflection.closedUpperHalfSpace normal) point)
    (htensor : ContDiffWithinAt ℝ ∞ tensor (NeumannReflection.closedUpperHalfSpace normal) point)
    (hdensity : ContDiffWithinAt ℝ ∞ density (NeumannReflection.closedUpperHalfSpace normal) point)
    (hprescribed : ContDiffWithinAt ℝ ∞ prescribed (NeumannReflection.closedUpperHalfSpace normal) point)
    (hgradient : ContDiffWithinAt ℝ ∞ prescribedGradient (NeumannReflection.closedUpperHalfSpace normal) point)
    (hpositive : ∀ᶠ other in 𝓝[NeumannReflection.closedUpperHalfSpace normal] point,
      (matrix other).PosDef) (slope : SpatialPoint) :
    ContDiffWithinAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint =>
      metricProfileSource scale hscale (fun other => positiveMatrixFrame (matrix other))
        density prescribed (fun other => CoordinateInitialData.matrixForm (tensor other))
        prescribedGradient pair.1 pair.2)
      (NeumannReflection.closedUpperHalfSpace normal ×ˢ univ) (point, slope) := by
  let half := NeumannReflection.closedUpperHalfSpace normal
  let product := half ×ˢ (univ : Set SpatialPoint)
  have hmatrixPair : ContDiffWithinAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint => matrix pair.1)
      product (point, slope) := hmatrix.comp (point, slope) contDiffWithinAt_fst (fun _ hp => hp.1)
  have htensorPair : ContDiffWithinAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint => tensor pair.1)
      product (point, slope) := htensor.comp (point, slope) contDiffWithinAt_fst (fun _ hp => hp.1)
  have hdensityPair : ContDiffWithinAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint => density pair.1)
      product (point, slope) := hdensity.comp (point, slope) contDiffWithinAt_fst (fun _ hp => hp.1)
  have hprescribedPair : ContDiffWithinAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint => prescribed pair.1)
      product (point, slope) := hprescribed.comp (point, slope) contDiffWithinAt_fst (fun _ hp => hp.1)
  have hgradientPair : ContDiffWithinAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint => prescribedGradient pair.1)
      product (point, slope) := hgradient.comp (point, slope) contDiffWithinAt_fst (fun _ hp => hp.1)
  have hslope : ContDiffWithinAt ℝ ∞ (Prod.snd : SpatialPoint × SpatialPoint → SpatialPoint)
      product (point, slope) := contDiffWithinAt_snd
  have hnearPositive : ∀ᶠ pair : SpatialPoint × SpatialPoint in 𝓝[product] (point, slope),
      (matrix pair.1).PosDef :=
    ((show ContinuousWithinAt Prod.fst product (point, slope) from continuousWithinAt_fst).tendsto_nhdsWithin (show MapsTo Prod.fst product half from fun _ hp => hp.1)).eventually hpositive
  have hnonnegative : ∀ᶠ pair : SpatialPoint × SpatialPoint in 𝓝[product] (point, slope),
      0 ≤ inner ℝ pair.2 (Elliptic.matrixCLM (matrix pair.1) pair.2) := by
    filter_upwards [hnearPositive] with pair hp
    rw [← positiveMatrixFrame_norm_sq (matrix pair.1) hp.posSemidef]
    positivity
  have hsource := rawCoordinateSource_contDiffWithinAt scale hscale
    (fun pair : SpatialPoint × SpatialPoint => matrix pair.1) (fun pair => tensor pair.1)
    (fun pair => prescribed pair.1) (fun pair => prescribedGradient pair.1) Prod.snd
    (show (point, slope) ∈ product from ⟨hpoint, mem_univ _⟩)
    hmatrixPair htensorPair hprescribedPair hgradientPair hslope hnonnegative
  have hequal : (fun pair : SpatialPoint × SpatialPoint =>
      metricProfileSource scale hscale (fun other => positiveMatrixFrame (matrix other))
        density prescribed (fun other => CoordinateInitialData.matrixForm (tensor other))
        prescribedGradient pair.1 pair.2) =ᶠ[𝓝[product] (point, slope)]
      (fun pair => density pair.1 * rawCoordinateSource scale hscale
        (matrix pair.1) (tensor pair.1) (prescribed pair.1) (prescribedGradient pair.1) pair.2) := by
    filter_upwards [hnearPositive] with pair hp
    exact frame_raw_source scale hscale (matrix pair.1) (tensor pair.1) hp
      (density pair.1) (prescribed pair.1) (prescribedGradient pair.1) pair.2
  exact (hdensityPair.mul hsource).congr_of_eventuallyEq_of_mem hequal ⟨hpoint, mem_univ _⟩


theorem metricProfileSource_firstJet_contDiffWithinAt (normal : SpatialIndex)
    (scale : ℝ) (hscale : 0 < scale) (matrix tensor : TensorField)
    (density prescribed : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ NeumannReflection.closedUpperHalfSpace normal)
    (hmatrix : ContDiffWithinAt ℝ ∞ matrix (NeumannReflection.closedUpperHalfSpace normal) point)
    (htensor : ContDiffWithinAt ℝ ∞ tensor (NeumannReflection.closedUpperHalfSpace normal) point)
    (hdensity : ContDiffWithinAt ℝ ∞ density (NeumannReflection.closedUpperHalfSpace normal) point)
    (hprescribed : ContDiffWithinAt ℝ ∞ prescribed (NeumannReflection.closedUpperHalfSpace normal) point)
    (hpositive : ∀ᶠ other in 𝓝[NeumannReflection.closedUpperHalfSpace normal] point,
      (matrix other).PosDef) (value : ℝ) (slope : SpatialPoint) (capillarity : ℝ) :
    ContDiffWithinAt ℝ ∞ (fun jet : SpatialPoint × (ℝ × SpatialPoint) =>
      metricProfileSource scale hscale (fun other => positiveMatrixFrame (matrix other))
        density prescribed (fun other => CoordinateInitialData.matrixForm (tensor other))
        (gradientWithin prescribed (NeumannReflection.closedUpperHalfSpace normal)) jet.1 jet.2.2 -
          capillarity * density jet.1 * jet.2.1)
      (NeumannReflection.closedUpperHalfSpace normal ×ˢ univ) (point, (value, slope)) := by
  let half := NeumannReflection.closedUpperHalfSpace normal
  let product := half ×ˢ (univ : Set (ℝ × SpatialPoint))
  have hgradient : ContDiffWithinAt ℝ ∞ (gradientWithin prescribed half) half point := by
    change ContDiffWithinAt ℝ ∞
      (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm
        (fderivWithin ℝ prescribed half other)) half point
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp_contDiffWithinAt
      point (hprescribed.fderivWithin_right (NeumannReflection.uniqueDiffOn_closedUpperHalfSpace normal)
        (m := ∞) (by simp) hpoint)
  have hsource := metricProfileSource_contDiffWithinAt normal scale hscale matrix tensor density prescribed
    (gradientWithin prescribed half) hpoint hmatrix htensor hdensity hprescribed hgradient hpositive slope
  have hmap : ContDiffWithinAt ℝ ∞
      (fun jet : SpatialPoint × (ℝ × SpatialPoint) => (jet.1, jet.2.2)) product (point, (value, slope)) :=
    contDiffWithinAt_fst.prodMk contDiffWithinAt_snd.snd
  have hsourceJet := hsource.comp (point, (value, slope)) hmap (show MapsTo (fun jet : SpatialPoint × (ℝ × SpatialPoint) => (jet.1, jet.2.2)) product (half ×ˢ univ) from fun _ hjet => ⟨hjet.1, mem_univ _⟩)
  have hdensityJet : ContDiffWithinAt ℝ ∞
      (fun jet : SpatialPoint × (ℝ × SpatialPoint) => density jet.1) product (point, (value, slope)) :=
    hdensity.comp (point, (value, slope)) contDiffWithinAt_fst (fun _ hjet => hjet.1)
  simpa only [Function.comp_apply] using!
    hsourceJet.sub ((contDiffWithinAt_const.mul hdensityJet).mul contDiffWithinAt_snd.fst)

end

end JSPPenrose.CoupledWarp
