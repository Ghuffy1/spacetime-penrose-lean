module

public import JSPPenrose.WallExteriorInteriorChart
public import JSPPenrose.WallExteriorDensity
public import JSPPenrose.WallExteriorGradient
public import JSPPenrose.CoordinateLaplacian
public import JSPPenrose.BoundaryCoordinateOperator
public import Mathlib.LinearAlgebra.Basis.Bilinear

/-!
Scalar Hessian contractions, the Laplacian, and the initial-data tensor
trace commute with the actual retained inclusion. The coordinate proof
holds on its positive interior and continuity reaches the new boundary.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.WallExterior

noncomputable section

open Bundle Filter Function Manifold Set
open scoped BigOperators Bundle ContDiff Manifold Topology Matrix.Norms.Elementwise

private theorem coordinateHessian_germ_eq {firstMetric secondMetric : TensorField}
    {firstScalar secondScalar : SpatialPoint → ℝ} {point : SpatialPoint}
    (hmetric : firstMetric =ᶠ[𝓝 point] secondMetric)
    (hscalar : firstScalar =ᶠ[𝓝 point] secondScalar) :
    coordinateHessian firstMetric firstScalar point = coordinateHessian secondMetric secondScalar point := by
  have hfirst (index : SpatialIndex) :
      partialDerivative index firstScalar point = partialDerivative index secondScalar point :=
    partialDerivative_congr hscalar index
  have hsecond (first second : SpatialIndex) :
      partialDerivative first (partialDerivative second firstScalar) point =
        partialDerivative first (partialDerivative second secondScalar) point := by
    apply partialDerivative_congr _ first
    filter_upwards [hscalar.eventuallyEq_nhds] with other hother
    exact partialDerivative_congr hother second
  ext first second
  simp only [coordinateHessian, hfirst, hsecond, coordinateChristoffel_congr hmetric]

private theorem coordinateLaplacian_germ_eq {firstMetric secondMetric : TensorField}
    {firstScalar secondScalar : SpatialPoint → ℝ} {point : SpatialPoint}
    (hmetric : firstMetric =ᶠ[𝓝 point] secondMetric)
    (hscalar : firstScalar =ᶠ[𝓝 point] secondScalar) :
    coordinateLaplacian firstMetric firstScalar point = coordinateLaplacian secondMetric secondScalar point := by
  simp only [coordinateLaplacian, tensorTrace, hmetric.eq_of_nhds,
    coordinateHessian_germ_eq hmetric hscalar]

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  (function : M → ℝ)
  (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
  (hinterior : Side function)
  (hregular : ∀ point, function point = 0 → mvfderiv (I := 𝓡∂ 3) function point ≠ 0)

theorem hessianTensor_pullback_of_positive (data : SmoothInitialData M)
    (hcompact : IsCompact {point : M | function point = 0})
    (scalar : M → ℝ) (hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ (point : Retained function) (hpositive : 0 < function point.val)
    (first second : SpatialTangent point),
    (restrictedData function hsmooth hinterior hregular data hcompact).hessianTensor
        (scalar ∘ (Subtype.val : Retained function → M)) point first second =
      data.hessianTensor scalar point.val
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : Retained function → M) point first)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : Retained function → M) point second) := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro point hpositive first second
  let actual := restrictedData function hsmooth hinterior hregular data hcompact
  let source := positiveSmoothChart function hsmooth hinterior hregular point
  let target := positiveCoordinates function hsmooth point
  let coordinate := source.chart point
  have hsource : point ∈ source.chart.source :=
    positiveCoordinates_mem_source function hsmooth hinterior point hpositive
  have hcoordinate : coordinate ∈ source.chart.target := source.chart.map_source hsource
  have htarget : coordinate ∈ target.chart.target := hcoordinate
  have hround : source.chart.symm coordinate = point := source.chart.left_inv hsource
  have hinverse : ((Subtype.val : Retained function → M) ∘ source.chart.symm) =ᶠ[𝓝 coordinate]
      target.chart.symm := by
    filter_upwards [target.chart.open_target.mem_nhds htarget] with other hother
    exact positiveChartInverse_val function hsmooth point hother
  have hvalue : (source.chart.symm coordinate).val = target.chart.symm coordinate := hinverse.eq_of_nhds
  have hscalarCoordinates :
      ((scalar ∘ (Subtype.val : Retained function → M)) ∘ source.chart.symm) =ᶠ[𝓝 coordinate]
        (scalar ∘ target.chart.symm) := by
    filter_upwards [hinverse] with other hother
    exact congrArg scalar hother
  have hmetric := (positiveSmoothChart_coordinate_germs function hsmooth hinterior hregular
    point data hcompact htarget).1
  let derivative := mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : Retained function → M)
    (source.chart.symm coordinate)
  have hdifferential := source.pullback_inverseDifferential target Subtype.val
    (inclusion_smooth function hsmooth hinterior hregular) coordinate hcoordinate hinverse
  have hvector (index : SpatialIndex) : derivative (source.coordinateBasis hcoordinate index) =
      target.coordinateBasis htarget index := by
    have h := congrArg
      (fun map : SpatialPoint →L[ℝ] SpatialTangent (target.chart.symm coordinate) =>
        map (spatialDirection index)) hdifferential
    change derivative (source.inverseDifferential coordinate (spatialDirection index)) =
      target.inverseDifferential coordinate (spatialDirection index) at h
    rw [source.coordinateBasis_apply, target.coordinateBasis_apply]
    exact h
  have hforms :
      (actual.hessianTensor (scalar ∘ (Subtype.val : Retained function → M))
        (source.chart.symm coordinate)).toLinearMap₁₂ =
      ((data.hessianTensor scalar (source.chart.symm coordinate).val).bilinearComp
        derivative derivative).toLinearMap₁₂ := by
    apply LinearMap.ext_basis (source.coordinateBasis hcoordinate) (source.coordinateBasis hcoordinate)
    intro first second
    change actual.hessianTensor (scalar ∘ (Subtype.val : Retained function → M))
        (source.chart.symm coordinate) (source.coordinateBasis hcoordinate first)
          (source.coordinateBasis hcoordinate second) =
      data.hessianTensor scalar (source.chart.symm coordinate).val
        (derivative (source.coordinateBasis hcoordinate first))
        (derivative (source.coordinateBasis hcoordinate second))
    rw [hvector first, hvector second]
    calc
      _ = coordinateHessian (source.metricInCoordinates actual)
          ((scalar ∘ (Subtype.val : Retained function → M)) ∘ source.chart.symm) coordinate first second := by
        simpa only [source.coordinateVector_eq_basis first hcoordinate,
          source.coordinateVector_eq_basis second hcoordinate] using
          source.hessianTensor_eq_coordinates actual (scalar ∘ (Subtype.val : Retained function → M))
            (hscalar.comp (inclusion_smooth function hsmooth hinterior hregular)) first second hcoordinate
      _ = coordinateHessian (target.metricInCoordinates data) (scalar ∘ target.chart.symm)
          coordinate first second := congrFun (congrFun (coordinateHessian_germ_eq hmetric hscalarCoordinates) first) second
      _ = data.hessianTensor scalar (target.chart.symm coordinate)
          (target.coordinateBasis htarget first) (target.coordinateBasis htarget second) := by
        symm
        simpa only [target.coordinateVector_eq_basis first htarget,
          target.coordinateVector_eq_basis second htarget] using
          target.hessianTensor_eq_coordinates data scalar hscalar first second htarget
      _ = _ := by rw [hvalue]
  have h := congrArg (fun form : SpatialTangent (source.chart.symm coordinate) →ₗ[ℝ]
      SpatialTangent (source.chart.symm coordinate) →ₗ[ℝ] ℝ => form first second) hforms
  change actual.hessianTensor (scalar ∘ (Subtype.val : Retained function → M))
      (source.chart.symm coordinate) first second =
    data.hessianTensor scalar (source.chart.symm coordinate).val
      (derivative first) (derivative second) at h
  dsimp only [derivative] at h
  rw [hround] at h
  exact h

theorem laplacian_pullback_of_positive (data : SmoothInitialData M)
    (hcompact : IsCompact {point : M | function point = 0})
    (scalar : M → ℝ) (hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ (point : Retained function) (hpositive : 0 < function point.val),
    (restrictedData function hsmooth hinterior hregular data hcompact).laplacian
        (scalar ∘ (Subtype.val : Retained function → M)) point = data.laplacian scalar point.val := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro point hpositive
  let actual := restrictedData function hsmooth hinterior hregular data hcompact
  let source := positiveSmoothChart function hsmooth hinterior hregular point
  let target := positiveCoordinates function hsmooth point
  let coordinate := source.chart point
  have hsource : point ∈ source.chart.source :=
    positiveCoordinates_mem_source function hsmooth hinterior point hpositive
  have hcoordinate : coordinate ∈ source.chart.target := source.chart.map_source hsource
  have htarget : coordinate ∈ target.chart.target := hcoordinate
  have hround : source.chart.symm coordinate = point := source.chart.left_inv hsource
  have hvalue : target.chart.symm coordinate = point.val := by
    change target.chart.symm (target.chart point.val) = point.val
    exact target.chart.left_inv hsource
  have hscalarCoordinates :
      ((scalar ∘ (Subtype.val : Retained function → M)) ∘ source.chart.symm) =ᶠ[𝓝 coordinate]
        (scalar ∘ target.chart.symm) := by
    filter_upwards [target.chart.open_target.mem_nhds htarget] with other hother
    exact congrArg scalar (positiveChartInverse_val function hsmooth point hother)
  have hmetric := (positiveSmoothChart_coordinate_germs function hsmooth hinterior hregular
    point data hcompact htarget).1
  have hfirst := source.laplacian_eq_coordinates actual (scalar ∘ (Subtype.val : Retained function → M))
    (hscalar.comp (inclusion_smooth function hsmooth hinterior hregular)) hcoordinate
  have hsecond := target.laplacian_eq_coordinates data scalar hscalar htarget
  rw [hround] at hfirst
  rw [hvalue] at hsecond
  exact hfirst.trans ((coordinateLaplacian_germ_eq hmetric hscalarCoordinates).trans hsecond.symm)

theorem laplacian_pullback (data : SmoothInitialData M)
    (hcompact : IsCompact {point : M | function point = 0})
    (scalar : M → ℝ) (hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ (point : Retained function),
    (restrictedData function hsmooth hinterior hregular data hcompact).laplacian
        (scalar ∘ (Subtype.val : Retained function → M)) point = data.laplacian scalar point.val := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro point
  let actual := restrictedData function hsmooth hinterior hregular data hcompact
  have hscalarPull := hscalar.comp (inclusion_smooth function hsmooth hinterior hregular)
  have hfirst : Continuous (actual.laplacian (scalar ∘ (Subtype.val : Retained function → M))) :=
    continuous_iff_continuousAt.mpr (fun _ => (actual.laplacian_smoothAt hscalarPull.contMDiffAt).continuousAt)
  have hsecond : Continuous (data.laplacian scalar ∘ (Subtype.val : Retained function → M)) :=
    (continuous_iff_continuousAt.mpr (fun _ => (data.laplacian_smoothAt hscalar.contMDiffAt).continuousAt)).comp
      continuous_subtype_val
  exact congrFun (scalar_eq_of_positivePart function hsmooth hinterior hregular hfirst hsecond
    (laplacian_pullback_of_positive function hsmooth hinterior hregular data hcompact scalar hscalar)) point

theorem hessianGradient_pullback (data : SmoothInitialData M)
    (hcompact : IsCompact {point : M | function point = 0})
    (scalar : M → ℝ) (hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ (point : Retained function),
    let actual := restrictedData function hsmooth hinterior hregular data hcompact
    actual.hessianTensor (scalar ∘ (Subtype.val : Retained function → M)) point
        (actual.gradient (scalar ∘ (Subtype.val : Retained function → M)) point)
        (actual.gradient (scalar ∘ (Subtype.val : Retained function → M)) point) =
      data.hessianTensor scalar point.val (data.gradient scalar point.val) (data.gradient scalar point.val) := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro point
  let actual := restrictedData function hsmooth hinterior hregular data hcompact
  let scalarPull := scalar ∘ (Subtype.val : Retained function → M)
  have hscalarPull := hscalar.comp (inclusion_smooth function hsmooth hinterior hregular)
  have hfirst : Continuous (fun point : Retained function => actual.hessianTensor scalarPull point
      (actual.gradient scalarPull point) (actual.gradient scalarPull point)) :=
    continuous_iff_continuousAt.mpr (fun _ =>
      (actual.hessianTensor_pairing_smooth hscalarPull.contMDiffAt
        (actual.gradient_smooth hscalarPull.contMDiffAt) (actual.gradient_smooth hscalarPull.contMDiffAt)).continuousAt)
  have hambient : Continuous (fun point : M => data.hessianTensor scalar point
      (data.gradient scalar point) (data.gradient scalar point)) :=
    continuous_iff_continuousAt.mpr (fun _ =>
      (data.hessianTensor_pairing_smooth hscalar.contMDiffAt
        (data.gradient_smooth hscalar.contMDiffAt) (data.gradient_smooth hscalar.contMDiffAt)).continuousAt)
  apply congrFun (scalar_eq_of_positivePart function hsmooth hinterior hregular hfirst
    (hambient.comp continuous_subtype_val) ?_) point
  intro other hpositive
  simp only [Function.comp_apply]
  rw [hessianTensor_pullback_of_positive function hsmooth hinterior hregular data hcompact scalar hscalar
    other hpositive, gradient_pushforward function hsmooth hinterior hregular data hcompact scalar hscalar]

theorem hessianUnitGradient_pullback (data : SmoothInitialData M)
    (hcompact : IsCompact {point : M | function point = 0})
    (scalar : M → ℝ) (hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ (point : Retained function),
    let actual := restrictedData function hsmooth hinterior hregular data hcompact
    actual.hessianTensor (scalar ∘ (Subtype.val : Retained function → M)) point
        (actual.unitGradient (scalar ∘ (Subtype.val : Retained function → M)) point)
        (actual.unitGradient (scalar ∘ (Subtype.val : Retained function → M)) point) =
      data.hessianTensor scalar point.val (data.unitGradient scalar point.val) (data.unitGradient scalar point.val) := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro point
  dsimp only
  simp only [SmoothInitialData.unitGradient, map_smul, smul_apply, smul_eq_mul,
    gradientNorm_pullback function hsmooth hinterior hregular data hcompact scalar hscalar,
    hessianGradient_pullback function hsmooth hinterior hregular data hcompact scalar hscalar]

theorem tensorTrace_pullback (data : SmoothInitialData M)
    (hcompact : IsCompact {point : M | function point = 0}) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ (point : Retained function),
    let actual := restrictedData function hsmooth hinterior hregular data hcompact
    actual.intrinsicTrace actual.secondFundamentalForm point =
      data.intrinsicTrace data.secondFundamentalForm point.val := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro point
  let actual := restrictedData function hsmooth hinterior hregular data hcompact
  have hfirst : Continuous (actual.intrinsicTrace actual.secondFundamentalForm) :=
    continuous_iff_continuousAt.mpr (fun _ =>
      (actual.intrinsicTrace_smoothAt actual.tensor_smooth.contMDiffAt).continuousAt)
  have hsecond : Continuous (data.intrinsicTrace data.secondFundamentalForm ∘
      (Subtype.val : Retained function → M)) :=
    (continuous_iff_continuousAt.mpr (fun _ =>
      (data.intrinsicTrace_smoothAt data.tensor_smooth.contMDiffAt).continuousAt)).comp
        continuous_subtype_val
  apply congrFun (scalar_eq_of_positivePart function hsmooth hinterior hregular hfirst hsecond ?_) point
  intro other hpositive
  let source := positiveSmoothChart function hsmooth hinterior hregular other
  let target := positiveCoordinates function hsmooth other
  let coordinate := source.chart other
  have hsource : other ∈ source.chart.source :=
    positiveCoordinates_mem_source function hsmooth hinterior other hpositive
  have hcoordinate : coordinate ∈ source.chart.target := source.chart.map_source hsource
  have htarget : coordinate ∈ target.chart.target := hcoordinate
  have hround : source.chart.symm coordinate = other := source.chart.left_inv hsource
  have hvalue : target.chart.symm coordinate = other.val := by
    change target.chart.symm (target.chart other.val) = other.val
    exact target.chart.left_inv hsource
  have hfields := positiveSmoothChart_coordinate_germs function hsmooth hinterior hregular
    other data hcompact htarget
  have hsourceTrace := source.intrinsicTrace_eq_coordinates actual actual.secondFundamentalForm hcoordinate
  have htargetTrace := target.intrinsicTrace_eq_coordinates data data.secondFundamentalForm htarget
  rw [hround] at hsourceTrace
  rw [hvalue] at htargetTrace
  simp only [Function.comp_apply]
  rw [hsourceTrace, htargetTrace]
  have hmetricPoint : source.metricInCoordinates actual coordinate =
      target.metricInCoordinates data coordinate := hfields.1.eq_of_nhds
  have htensorPoint : source.tensorInCoordinates actual coordinate =
      target.tensorInCoordinates data coordinate := hfields.2.eq_of_nhds
  simp only [tensorTrace, SmoothCoordinateChart.tensorComponents_secondFundamentalForm]
  rw [hmetricPoint, htensorPoint]

end

end JSPPenrose.WallExterior
