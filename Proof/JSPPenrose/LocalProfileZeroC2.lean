module

public import JSPPenrose.MetricProfileExtensions
public import JSPPenrose.MetricProfileZeroC2

/-! Interior C2 regularity for the original zero-viscosity profile equation. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise
open JSPPenrose.NonlinearEvans
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem exists_local_zero_profile_C2_of_coordinate_weak_equation
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (coordinateDomain : Set SpatialPoint) (hopen : IsOpen coordinateDomain)
    (hball : closedBall center radius ⊆ coordinateDomain)
    (base tensor : TensorField) (prescribed : SpatialPoint → ℝ)
    (hbase : ∀ point ∈ coordinateDomain, ContDiffAt ℝ ∞ base point)
    (htensor : ∀ point ∈ coordinateDomain, ContDiffAt ℝ ∞ tensor point)
    (hprescribed : ∀ point ∈ coordinateDomain, ContDiffAt ℝ ∞ prescribed point)
    (hpositive : ∀ point ∈ coordinateDomain, (base point).PosDef)
    (scale : ℝ) (hscale : 0 < scale) (capillarity slopeBound : ℝ) (hslopeBound : 0 ≤ slopeBound)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (valueBound : ℝ) (hvalueBound : 0 ≤ valueBound)
    (hvalue : ∀ᵐ point ∂volume.restrict (ball center radius), |graph 0 point| ≤ valueBound)
    (hslope : ∀ᵐ point ∂volume.restrict (ball center radius),
      ‖vectorOfClasses (fun index => graph index.succ) point‖ ≤ slopeBound)
    (hequation : ∀ test : SpatialPoint → ℝ, IsTestFn (ball center radius) test →
      (∫ point in ball center radius, inner ℝ
        (metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame ((base other)⁻¹))
          (fun other => Real.sqrt (base other).det) prescribed 0 point
          (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) +
      capillarity * (∫ point in ball center radius,
        Real.sqrt (base point).det * graph 0 point * test point) =
      ∫ point in ball center radius,
        metricProfileSource scale hscale (fun other => positiveMatrixFrame ((base other)⁻¹))
          (fun other => Real.sqrt (base other).det) prescribed
          (fun other => CoordinateInitialData.matrixForm (tensor other)) (gradient prescribed) point
          (vectorOfClasses (fun index => graph index.succ) point) * test point) :
    ∃ representative : SpatialPoint → ℝ, ∃ innerRadius > (0 : ℝ), innerRadius < radius ∧
      ContDiffOn ℝ 2 representative (ball center innerRadius) ∧
      (representative =ᵐ[volume.restrict (ball center innerRadius)] graph 0) ∧
      ∀ direction, (partialD direction representative)
        =ᵐ[volume.restrict (ball center innerRadius)] graph direction.succ := by
  obtain ⟨matrixExtension, tensorExtension, densityExtension, prescribedExtension, neighborhood,
    hneighborhood, hclosedNeighborhood, hneighborhoodDomain, hmatrixSmooth, htensorSmooth,
    hdensitySmooth, hprescribedSmooth, hmatrixPositive, hdensityPositive,
    hmatrixEqual, hdensityEqual, htensorEqual, hprescribedEqual, hgradientEqual,
    matrixBound, densityLower, densityUpper, matrixLower, frameBound, weightBound,
    tensorBound, prescribedBound, gradientBound, hmatrixBound, hdensityLower,
    hdensityUpper, hmatrixLower, hframeBound, hweightBound, htensorBound,
    hprescribedBound, hgradientBound, hmatrixNorm, hdensityNorm, hframeNorm,
    hweightNorm, htensorNorm, hprescribedNorm, hgradientNorm, hdensityFloor, hmatrixFloor⟩ :=
      exists_metric_profile_extensions center radius hradius.le coordinateDomain hopen hball
        base tensor prescribed hbase htensor hprescribed hpositive
  let region := ball center radius
  have hregion : region ⊆ neighborhood := ball_subset_closedBall.trans hclosedNeighborhood
  have hgradientContinuous : Continuous (gradient prescribedExtension) := by
    change Continuous (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm
      (fderiv ℝ prescribedExtension point))
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp
      (hprescribedSmooth.continuous_fderiv (by simp))
  let sourceBound := densityUpper * ((Module.finrank ℝ SpatialPoint + 1) *
    (tensorBound * frameBound ^ 2) + scale * (frameBound * gradientBound))
  have hsourceBound : 0 ≤ sourceBound := by dsimp only [sourceBound]; positivity
  have hsourceNorm (point covector : SpatialPoint) :
      |metricProfileSource scale hscale (fun other => positiveMatrixFrame (matrixExtension other))
        densityExtension prescribedExtension
        (fun other => CoordinateInitialData.matrixForm (tensorExtension other))
        (gradient prescribedExtension) point covector| ≤ sourceBound :=
    metricProfileSource_bound scale hscale (fun other => positiveMatrixFrame (matrixExtension other))
      densityExtension prescribedExtension
      (fun other => CoordinateInitialData.matrixForm (tensorExtension other))
      (gradient prescribedExtension) frameBound densityUpper tensorBound gradientBound
      hframeBound hdensityUpper htensorBound hgradientBound hframeNorm hdensityNorm htensorNorm
      hgradientNorm point covector
  have hfluxEqual (point : SpatialPoint) (hpoint : point ∈ region) (covector : SpatialPoint) :
      metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame (matrixExtension other))
        densityExtension prescribedExtension 0 point covector =
      metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame ((base other)⁻¹))
        (fun other => Real.sqrt (base other).det) prescribed 0 point covector := by
    simp only [metricViscousProfileFlux, viscousProfileFlux,
      hmatrixEqual (hregion hpoint), hdensityEqual (hregion hpoint), hprescribedEqual (hregion hpoint)]
  have hsourceEqual (point : SpatialPoint) (hpoint : point ∈ region) (covector : SpatialPoint) :
      metricProfileSource scale hscale (fun other => positiveMatrixFrame (matrixExtension other))
        densityExtension prescribedExtension
        (fun other => CoordinateInitialData.matrixForm (tensorExtension other))
        (gradient prescribedExtension) point covector =
      metricProfileSource scale hscale (fun other => positiveMatrixFrame ((base other)⁻¹))
        (fun other => Real.sqrt (base other).det) prescribed
        (fun other => CoordinateInitialData.matrixForm (tensor other)) (gradient prescribed) point covector := by
    simp only [metricProfileSource, profileTensorSource, frameTensor,
      hmatrixEqual (hregion hpoint), hdensityEqual (hregion hpoint), htensorEqual (hregion hpoint),
      hgradientEqual (hregion hpoint), hprescribedEqual (hregion hpoint)]
  have hlocal (test : SpatialPoint → ℝ) (htest : IsTestFn region test) :
      (∫ point in region, inner ℝ
        (metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame (matrixExtension other))
          densityExtension prescribedExtension 0 point
          (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) +
      capillarity * (∫ point in region, densityExtension point * graph 0 point * test point) =
      ∫ point in region, metricProfileSource scale hscale
        (fun other => positiveMatrixFrame (matrixExtension other)) densityExtension prescribedExtension
        (fun other => CoordinateInitialData.matrixForm (tensorExtension other)) (gradient prescribedExtension)
        point (vectorOfClasses (fun index => graph index.succ) point) * test point := by
    have hfluxIntegral : (∫ point in region, inner ℝ
        (metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame (matrixExtension other))
          densityExtension prescribedExtension 0 point
          (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) =
        ∫ point in region, inner ℝ
          (metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame ((base other)⁻¹))
            (fun other => Real.sqrt (base other).det) prescribed 0 point
            (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point) := by
      apply setIntegral_congr_fun isOpen_ball.measurableSet
      intro point hpoint
      exact congrArg (fun v => inner ℝ v (gradient test point)) (hfluxEqual point hpoint _)
    have hvalueIntegral : (∫ point in region, densityExtension point * graph 0 point * test point) =
        ∫ point in region, Real.sqrt (base point).det * graph 0 point * test point := by
      apply setIntegral_congr_fun isOpen_ball.measurableSet
      intro point hpoint
      exact congrArg (fun t => t * graph 0 point * test point) (hdensityEqual (hregion hpoint))
    have hsourceIntegral : (∫ point in region, metricProfileSource scale hscale
        (fun other => positiveMatrixFrame (matrixExtension other)) densityExtension prescribedExtension
        (fun other => CoordinateInitialData.matrixForm (tensorExtension other)) (gradient prescribedExtension)
        point (vectorOfClasses (fun index => graph index.succ) point) * test point) =
        ∫ point in region, metricProfileSource scale hscale
          (fun other => positiveMatrixFrame ((base other)⁻¹)) (fun other => Real.sqrt (base other).det)
          prescribed (fun other => CoordinateInitialData.matrixForm (tensor other)) (gradient prescribed)
          point (vectorOfClasses (fun index => graph index.succ) point) * test point := by
      apply setIntegral_congr_fun isOpen_ball.measurableSet
      intro point hpoint
      exact congrArg (fun t => t * test point) (hsourceEqual point hpoint _)
    rw [hfluxIntegral, hvalueIntegral, hsourceIntegral]
    exact hequation test htest
  exact exists_zero_viscosity_profile_C2_representative center radius hradius
    matrixExtension tensorExtension hmatrixSmooth.continuous htensorSmooth.continuous
    (fun point => (hmatrixPositive point).posSemidef) densityExtension prescribedExtension
    hdensitySmooth.continuous hprescribedSmooth.continuous hgradientContinuous
    hmatrixSmooth.contDiffOn htensorSmooth.contDiffOn hdensitySmooth.contDiffOn hprescribedSmooth.contDiffOn
    (fun point _ => hmatrixPositive point) densityLower matrixLower hdensityLower hmatrixLower
    hdensityFloor hmatrixFloor scale hscale capillarity slopeBound hslopeBound sourceBound valueBound
    hsourceBound hvalueBound hsourceNorm graph hgraph hvalue hslope hlocal

end

end JSPPenrose.CoupledWarp
