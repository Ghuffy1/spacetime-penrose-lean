module

public import JSPPenrose.MetricProfileExtensions
public import JSPPenrose.MetricProfileZeroC1

/-! Zero-viscosity interior C1 regularity with a C1 prescribed field. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise
open JSPPenrose.NonlinearEvans
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem exists_local_zero_profile_C1_of_coordinate_weak_equation
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (coordinateDomain : Set SpatialPoint) (hopen : IsOpen coordinateDomain)
    (hball : closedBall center radius ⊆ coordinateDomain)
    (base tensor : TensorField) (prescribed : SpatialPoint → ℝ)
    (hbase : ∀ point ∈ coordinateDomain, ContDiffAt ℝ ∞ base point)
    (htensor : ∀ point ∈ coordinateDomain, ContDiffAt ℝ ∞ tensor point)
    (hprescribed : ∀ point ∈ coordinateDomain, ContDiffAt ℝ 1 prescribed point)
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
    ∃ representative : SpatialPoint → ℝ,
      ContDiffOn ℝ 1 representative (ball center (radius / 8)) ∧
      (representative =ᵐ[volume.restrict (ball center (radius / 8))] graph 0) ∧
      (∀ direction, (partialD direction representative)
        =ᵐ[volume.restrict (ball center (radius / 8))] graph direction.succ) ∧
      ∀ direction, ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
        ∀ x ∈ ball center (radius / 8), ∀ y ∈ ball center (radius / 8),
          |partialD direction representative y - partialD direction representative x| ≤
            constant * dist y x ^ exponent := by
  obtain ⟨matrixExtension, tensorExtension, densityExtension, _zeroExtension, neighborhood,
    hneighborhood, hclosedNeighborhood, hneighborhoodDomain, hmatrixSmooth, htensorSmooth,
    hdensitySmooth, _hzeroSmooth, hmatrixPositive, hdensityPositive,
    hmatrixEqual, hdensityEqual, htensorEqual, _hzeroEqual, _hzeroGradientEqual,
    matrixBound, densityLower, densityUpper, matrixLower, frameBound, weightBound,
    tensorBound, _zeroBound, _zeroGradientBound, hmatrixBound, hdensityLower,
    hdensityUpper, hmatrixLower, hframeBound, hweightBound, htensorBound,
    _hzeroBound, _hzeroGradientBound, hmatrixNorm, hdensityNorm, hframeNorm,
    hweightNorm, htensorNorm, _hzeroNorm, _hzeroGradientNorm, hdensityFloor, hmatrixFloor⟩ :=
      exists_metric_profile_extensions center radius hradius.le coordinateDomain hopen hball
        base tensor (fun _ => 0) hbase htensor (fun _ _ => contDiffAt_const) hpositive
  obtain ⟨larger, hlarger, hballLarger, hlargerDomain⟩ :=
    exists_compact_between (isCompact_closedBall center radius) hopen hball
  obtain ⟨cutoff, hcutoff, hcutoffCompact, hcutoffDomain, hcutoffOne, _hcutoffRange⟩ :=
    Elliptic.exists_smooth_cutoff_one_on_compact hlarger hopen hlargerDomain
  let prescribedExtension := fun point => cutoff point * prescribed point
  have hprescribedSmooth : ContDiff ℝ 1 prescribedExtension := by
    apply contDiff_iff_contDiffAt.mpr
    intro point
    by_cases hp : point ∈ tsupport cutoff
    · exact (hcutoff.of_le (by norm_num)).contDiffAt.mul (hprescribed point (hcutoffDomain hp))
    · apply (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : SpatialPoint => (0 : ℝ)) point).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with other ho
      simp only [prescribedExtension, ho, Pi.zero_apply, zero_mul]
  have hprescribedGerm (point : SpatialPoint) (hp : point ∈ closedBall center radius) :
      prescribedExtension =ᶠ[𝓝 point] prescribed := by
    have hmem : larger ∈ 𝓝 point := mem_of_superset (isOpen_interior.mem_nhds (hballLarger hp)) interior_subset
    filter_upwards [hmem] with other ho
    simp only [prescribedExtension, hcutoffOne other ho, one_mul]
  have hprescribedEqual (point : SpatialPoint) (hp : point ∈ closedBall center radius) :
      prescribedExtension point = prescribed point := (hprescribedGerm point hp).self_of_nhds
  have hgradientEqual (point : SpatialPoint) (hp : point ∈ closedBall center radius) :
      gradient prescribedExtension point = gradient prescribed point := by
    change (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ prescribedExtension point) =
      (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ prescribed point)
    rw [(hprescribedGerm point hp).fderiv_eq]
  let region := ball center radius
  have hregion : region ⊆ neighborhood := ball_subset_closedBall.trans hclosedNeighborhood
  have hgradientContinuous : Continuous (gradient prescribedExtension) := by
    change Continuous (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm
      (fderiv ℝ prescribedExtension point))
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp
      (hprescribedSmooth.continuous_fderiv one_ne_zero)
  obtain ⟨rawGradientBound, hrawGradientBound⟩ := hcutoffCompact.exists_bound_of_continuousOn
    hgradientContinuous.continuousOn
  let gradientBound := max rawGradientBound 0
  have hgradientBound : 0 ≤ gradientBound := le_max_right _ _
  have hgradientNorm (point : SpatialPoint) : ‖gradient prescribedExtension point‖ ≤ gradientBound := by
    by_cases hp : point ∈ tsupport cutoff
    · exact (hrawGradientBound point hp).trans (le_max_left _ _)
    · have hzero : prescribedExtension =ᶠ[𝓝 point] (fun _ => (0 : ℝ)) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with other ho
        simp only [prescribedExtension, ho, Pi.zero_apply, zero_mul]
      have hgradZero : gradient prescribedExtension point = 0 := by
        change (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ prescribedExtension point) = 0
        rw [hzero.fderiv_eq, fderiv_const_apply]
        exact map_zero _
      rw [hgradZero, norm_zero]
      exact hgradientBound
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
      hmatrixEqual (hregion hpoint), hdensityEqual (hregion hpoint), hprescribedEqual point (ball_subset_closedBall hpoint)]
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
      hgradientEqual point (ball_subset_closedBall hpoint), hprescribedEqual point (ball_subset_closedBall hpoint)]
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
  have hsourceContinuous : Continuous (fun pair : SpatialPoint × SpatialPoint =>
      metricProfileSource scale hscale (fun other => positiveMatrixFrame (matrixExtension other))
        densityExtension prescribedExtension (fun other => CoordinateInitialData.matrixForm (tensorExtension other))
        (gradient prescribedExtension) pair.1 pair.2) :=
    metricProfileSource_continuous scale hscale (fun other => positiveMatrixFrame (matrixExtension other))
      (positiveMatrixFrame_continuous matrixExtension hmatrixSmooth.continuous
        (fun point => (hmatrixPositive point).posSemidef)) densityExtension prescribedExtension
      hdensitySmooth.continuous hprescribedSmooth.continuous
      (fun other => CoordinateInitialData.matrixForm (tensorExtension other))
      (CoordinateInitialData.matrixForm_contDiff.continuous.comp htensorSmooth.continuous)
      (gradient prescribedExtension) hgradientContinuous
  exact exists_zero_viscosity_profile_C1_representative center radius hradius
    matrixExtension hmatrixSmooth.continuous (fun point => (hmatrixPositive point).posSemidef)
    densityExtension prescribedExtension hdensitySmooth.continuous hprescribedSmooth.continuous
    (hmatrixSmooth.of_le (by norm_num)).contDiffOn
    (hdensitySmooth.of_le (by norm_num)).contDiffOn hprescribedSmooth.contDiffOn
    (fun point _ => hmatrixPositive point) densityLower matrixLower hdensityLower hmatrixLower
    hdensityFloor hmatrixFloor scale hscale capillarity slopeBound hslopeBound
    _ hsourceContinuous sourceBound valueBound hsourceBound hvalueBound hsourceNorm graph hgraph hvalue hslope hlocal

end

end JSPPenrose.CoupledWarp
