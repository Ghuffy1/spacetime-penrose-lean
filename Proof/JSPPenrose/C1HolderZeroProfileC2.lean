module

public import JSPPenrose.MetricProfileZeroC1
public import JSPPenrose.MetricProfileC2
public import JSPPenrose.NonlinearTestWeakHessian
public import JSPPenrose.C1JointFluxC2
public import JSPPenrose.ProfileFirstJetHolder

/-! Local C2 regularity of the same bounded-gradient zero-viscosity weak solution. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff RealInnerProductSpace Topology NNReal MatrixOrder Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NonlinearEvans JSPPenrose.VectorWeakChain

theorem exists_C1_holder_prescribed_zero_profile_C2_representative
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (matrix tensor : SpatialPoint → CovariantTensor) (hmatrix : Continuous matrix)
    (htensor : Continuous tensor) (hsemidefinite : ∀ point, (matrix point).PosSemidef)
    (density prescribed : SpatialPoint → ℝ) (hdensity : Continuous density)
    (hprescribed : Continuous prescribed) (hgradient : Continuous (gradient prescribed))
    (hmatrixSmooth : ContDiffOn ℝ ∞ matrix (closedBall center radius))
    (htensorSmooth : ContDiffOn ℝ ∞ tensor (closedBall center radius))
    (hdensitySmooth : ContDiffOn ℝ ∞ density (closedBall center radius))
    (hprescribedC1 : ContDiffOn ℝ 1 prescribed (closedBall center radius))
    (prescribedHolderConstant prescribedExponent : ℝ≥0) (hprescribedExponent : 0 < prescribedExponent)
    (hprescribedHolder : HolderOnWith prescribedHolderConstant prescribedExponent
      (gradient prescribed) (closedBall center radius))
    (hpositive : ∀ point ∈ closedBall center radius, (matrix point).PosDef)
    (densityLower matrixLower : ℝ) (hdensityLower : 0 < densityLower)
    (hmatrixLower : 0 < matrixLower)
    (hdensityPositive : ∀ point ∈ closedBall center radius, densityLower ≤ density point)
    (hmatrixCoercive : ∀ point ∈ closedBall center radius, ∀ vector : SpatialPoint,
      matrixLower * ‖vector‖ ^ 2 ≤ inner ℝ vector (Elliptic.matrixCLM (matrix point) vector))
    (scale : ℝ) (hscale : 0 < scale) (capillarity slopeBound : ℝ) (hslopeBound : 0 ≤ slopeBound)
    (sourceBound heightBound : ℝ) (hsourceBound : 0 ≤ sourceBound) (hheightBound : 0 ≤ heightBound)
    (hsourceNorm : ∀ point vector, |metricProfileSource scale hscale
      (fun other => positiveMatrixFrame (matrix other)) density prescribed
      (fun other => CoordinateInitialData.matrixForm (tensor other)) (gradient prescribed) point vector| ≤ sourceBound)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (hheight : ∀ᵐ point ∂volume.restrict (ball center radius), |graph 0 point| ≤ heightBound)
    (hslope : ∀ᵐ point ∂volume.restrict (ball center radius),
      ‖vectorOfClasses (fun index => graph index.succ) point‖ ≤ slopeBound)
    (hequation : ∀ test : SpatialPoint → ℝ, IsTestFn (ball center radius) test →
      (∫ point in ball center radius, inner ℝ
        (metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame (matrix other))
          density prescribed 0 point (vectorOfClasses (fun index => graph index.succ) point))
        (gradient test point)) +
      capillarity * (∫ point in ball center radius, density point * graph 0 point * test point) =
        ∫ point in ball center radius, metricProfileSource scale hscale
          (fun other => positiveMatrixFrame (matrix other)) density prescribed
          (fun other => CoordinateInitialData.matrixForm (tensor other)) (gradient prescribed) point
          (vectorOfClasses (fun index => graph index.succ) point) * test point) :
    ∃ representative : SpatialPoint → ℝ, ∃ innerRadius > (0 : ℝ), innerRadius < radius ∧
      ContDiffOn ℝ 2 representative (ball center innerRadius) ∧
      (representative =ᵐ[volume.restrict (ball center innerRadius)] graph 0) ∧
      ∀ direction, (partialD direction representative)
        =ᵐ[volume.restrict (ball center innerRadius)] graph direction.succ := by
  let region := ball center radius
  let frame := fun point => positiveMatrixFrame (matrix point)
  let flux := metricViscousProfileFlux scale hscale frame density prescribed 0
  let rawSource := metricProfileSource scale hscale frame density prescribed
    (fun other => CoordinateInitialData.matrixForm (tensor other)) (gradient prescribed)
  have hframe : Continuous frame := positiveMatrixFrame_continuous matrix hmatrix hsemidefinite
  have hsourceContinuous : Continuous (Function.uncurry rawSource) :=
    metricProfileSource_continuous scale hscale frame hframe density prescribed hdensity hprescribed
      (fun other => CoordinateInitialData.matrixForm (tensor other))
      (CoordinateInitialData.matrixForm_contDiff.continuous.comp htensor) (gradient prescribed) hgradient
  have hmatrixC1 : ContDiffOn ℝ 1 matrix (closedBall center radius) :=
    hmatrixSmooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hdensityC1 : ContDiffOn ℝ 1 density (closedBall center radius) :=
    hdensitySmooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  obtain ⟨representative, hC1, hvalue, hpartial, hpartialHolder⟩ :=
    exists_zero_viscosity_profile_C1_representative center radius hradius matrix hmatrix hsemidefinite
      density prescribed hdensity hprescribed hmatrixC1 hdensityC1 hprescribedC1 hpositive
      densityLower matrixLower hdensityLower hmatrixLower hdensityPositive hmatrixCoercive
      scale hscale capillarity slopeBound hslopeBound rawSource hsourceContinuous
      sourceBound heightBound hsourceBound hheightBound hsourceNorm graph hgraph hheight hslope hequation
  obtain ⟨holderRadius, hholderRadius, hholderSmall, exponent, hexponent, hexponentOne,
    holderConstant, hholder⟩ := exists_gradient_holder_of_partial_bounds center
      (by linarith : 0 < radius / 8) representative hpartialHolder
  have hholderOuter : holderRadius < radius := lt_of_le_of_lt hholderSmall (by linarith)
  have hholderRegion : ball center holderRadius ⊆ region := ball_subset_ball hholderOuter.le
  have hholderC1 : ContDiffOn ℝ 1 representative (ball center holderRadius) :=
    hC1.mono (ball_subset_ball hholderSmall)
  have hfluxContinuous : Continuous (Function.uncurry flux) :=
    metricViscousProfileFlux_continuous scale hscale frame hframe density prescribed hdensity hprescribed 0
  let extended := metricProfileEllipticExtension scale hscale frame density prescribed slopeBound
  have hextendedContinuous : Continuous (Function.uncurry extended) :=
    metricProfileEllipticExtension_continuous scale hscale frame hframe density prescribed hdensity hprescribed slopeBound
  obtain ⟨ellipticity, extendedLip, spatialLip, hellipticity, hextendedLip, hspatialLip,
    hmonotone, hextendedLipschitz, hspatial⟩ := zero_profile_local_bounds center radius hradius matrix hmatrix
      hsemidefinite density prescribed hdensity hprescribed hmatrixC1 hdensityC1 hprescribedC1 hpositive
      densityLower matrixLower hdensityLower hmatrixLower hdensityPositive hmatrixCoercive scale hscale slopeBound hslopeBound
  have hextendedAE : ∀ᵐ point ∂volume.restrict region,
      extended point (vectorOfClasses (fun index => graph index.succ) point) =
        flux point (vectorOfClasses (fun index => graph index.succ) point) := by
    filter_upwards [hslope] with point hpoint
    exact metricProfileEllipticExtension_eq scale hscale frame density prescribed slopeBound hslopeBound
      point (vectorOfClasses (fun index => graph index.succ) point) hpoint
  obtain ⟨frameBound, hframeNorm⟩ := (isCompact_closedBall center radius).exists_bound_of_continuousOn hframe.continuousOn
  obtain ⟨rawDensityBound, hrawDensityNorm⟩ := (isCompact_closedBall center radius).exists_bound_of_continuousOn hdensity.continuousOn
  let vectorLip := max rawDensityBound 0 * (Real.exp 1 + |(0 : ℝ)|) * (max frameBound 0) ^ 2
  have hlipschitz (point : SpatialPoint) (hpoint : point ∈ closedBall center radius) (first second : SpatialPoint) :
      ‖flux point first - flux point second‖ ≤ vectorLip * ‖first - second‖ := by
    apply metricViscousProfileFlux_lipschitz_bound scale hscale frame density prescribed 0
      (max frameBound 0) (max rawDensityBound 0) (le_max_right _ _) (le_max_right _ _) point
    · exact (hframeNorm point hpoint).trans (le_max_left _ _)
    · simpa only [Real.norm_eq_abs] using (hrawDensityNorm point hpoint).trans (le_max_left _ _)
  letI : IsFiniteMeasure (volume.restrict region) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  obtain ⟨densityBound, hdensityBound⟩ := (isCompact_closedBall center radius).exists_bound_of_continuousOn
    hdensity.continuousOn
  have hdensityAE : ∀ᵐ point ∂volume.restrict region, ‖density point‖ ≤ densityBound := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hpoint
    exact hdensityBound point (ball_subset_closedBall hpoint)
  let weightedValue := BoundedL2Multiplier.scalar density hdensity.aestronglyMeasurable
    densityBound hdensityAE (graph 0)
  let sourceClass := BoundedL2Superposition.lift rawSource hsourceContinuous sourceBound hsourceNorm
    (vectorOfClasses (fun index => graph index.succ))
  let forcing := sourceClass - capillarity • weightedValue
  have hforcing : forcing =ᵐ[volume.restrict region] fun point =>
      rawSource point (vectorOfClasses (fun index => graph index.succ) point) -
        capillarity * density point * graph 0 point := by
    filter_upwards [Lp.coeFn_sub sourceClass (capillarity • weightedValue),
      Lp.coeFn_smul capillarity weightedValue,
      BoundedL2Superposition.lift_ae rawSource hsourceContinuous sourceBound hsourceNorm
        (vectorOfClasses (fun index => graph index.succ)),
      BoundedL2Multiplier.scalar_ae density hdensity.aestronglyMeasurable densityBound hdensityAE (graph 0)]
      with point hsub hsmul hsourceAt hvalueAt
    change (sourceClass - capillarity • weightedValue) point = _
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hsourceAt, hvalueAt]
    ring
  have hcompleted (test : SpatialPoint → ℝ) (htest : IsTestFn region test) :
      (∫ point in region, inner ℝ
        (flux point (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) =
        ∫ point in region, forcing point * test point := by
    have hsourceProduct : IntegrableOn
        (fun point => rawSource point (vectorOfClasses (fun index => graph index.succ) point) * test point)
        region volume := ((Lp.memLp sourceClass).integrable_mul htest.memLp).congr
      ((BoundedL2Superposition.lift_ae rawSource hsourceContinuous sourceBound hsourceNorm
        (vectorOfClasses (fun index => graph index.succ))).mono fun point hpoint => congrArg (fun v => v * test point) hpoint)
    have hvalueProduct : IntegrableOn (fun point => density point * graph 0 point * test point) region volume :=
      ((Lp.memLp weightedValue).integrable_mul htest.memLp).congr
        ((BoundedL2Multiplier.scalar_ae density hdensity.aestronglyMeasurable densityBound hdensityAE (graph 0)).mono
          fun point hpoint => congrArg (fun v => v * test point) hpoint)
    calc
      _ = (∫ point in region,
          rawSource point (vectorOfClasses (fun index => graph index.succ) point) * test point) -
          capillarity * (∫ point in region, density point * graph 0 point * test point) := by
        linarith only [hequation test htest]
      _ = ∫ point in region, forcing point * test point := by
        rw [← integral_const_mul capillarity,
          ← integral_sub hsourceProduct (hvalueProduct.const_mul capillarity)]
        apply integral_congr_ae
        filter_upwards [hforcing] with point hpoint
        rw [hpoint]
        ring
  have hextendedEquation (test : SpatialPoint → ℝ) (htest : IsTestFn region test) :
      (∫ point in region, inner ℝ
        (extended point (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) =
        ∫ point in region, forcing point * test point := by
    refine (integral_congr_ae ?_).trans (hcompleted test htest)
    filter_upwards [hextendedAE] with point hpoint
    exact congrArg (fun value : SpatialPoint => inner ℝ value (gradient test point)) hpoint
  obtain ⟨hessian, hweakHessian⟩ := exists_weak_hessian_of_nonlinear_test_equation center radius holderRadius
    hholderRadius hholderOuter extended hextendedContinuous.measurable ellipticity extendedLip spatialLip
    hellipticity hextendedLip hspatialLip
    (fun point _ => metricProfileEllipticExtension_zero scale hscale frame density prescribed slopeBound point)
    hmonotone hextendedLipschitz hspatial graph hgraph forcing hextendedEquation
  have hpartialLocal (direction : SpatialIndex) : partialD direction representative
      =ᵐ[volume.restrict (ball center holderRadius)] graph direction.succ :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hholderSmall) (hpartial direction)
  have hweakRepresentative (direction : SpatialIndex) : HasWeakGradOn (ball center holderRadius)
      (partialD direction representative) (fun index => hessian direction index) :=
    (hweakHessian direction).congr_ae (hpartialLocal direction).symm (fun _ => EventuallyEq.rfl)
  have hpartialLp (direction : SpatialIndex) : MemLp (partialD direction representative) 2
      (volume.restrict (ball center holderRadius)) :=
    ((Lp.memLp (graph direction.succ)).mono_measure
      (Measure.restrict_mono hholderRegion le_rfl)).ae_eq (hpartialLocal direction).symm
  have hopenMatrix : ContDiffOn ℝ ∞ matrix region := hmatrixSmooth.mono ball_subset_closedBall
  have hopenTensor : ContDiffOn ℝ ∞ tensor region := htensorSmooth.mono ball_subset_closedBall
  have hopenDensity : ContDiffOn ℝ ∞ density region := hdensitySmooth.mono ball_subset_closedBall
  have hopenPrescribed : ContDiffOn ℝ 1 prescribed region := hprescribedC1.mono ball_subset_closedBall
  have hfluxSmooth := metricProfileFlux_contDiffOn_one scale hscale matrix density prescribed region
    isOpen_ball hopenMatrix hopenDensity hopenPrescribed
      (fun point hpoint => hpositive point (ball_subset_closedBall hpoint))
  have hfluxEq : Function.uncurry flux =
      fun pair : SpatialPoint × SpatialPoint => metricProfileFlux scale hscale frame density prescribed pair.1 pair.2 := by
    funext pair
    change metricViscousProfileFlux scale hscale frame density prescribed 0 pair.1 pair.2 = _
    simp [metricViscousProfileFlux_eq]
  have actualSmooth : ContDiffOn ℝ 1 (Function.uncurry flux) (region ×ˢ (univ : Set SpatialPoint)) := by
    rw [hfluxEq]
    exact hfluxSmooth
  have hjointDerivative (point : SpatialPoint) (hpoint : point ∈ region) :
      jointFluxPrincipal (Function.uncurry flux) representative point =
        metricProfileSlopeDerivative scale hscale frame density prescribed 0 point (gradient representative point) := by
    have mem : (point, gradient representative point) ∈ region ×ˢ (univ : Set SpatialPoint) := ⟨hpoint,mem_univ _⟩
    have hop : IsOpen (region ×ˢ (univ : Set SpatialPoint)) := (show IsOpen region from isOpen_ball).prod isOpen_univ
    unfold jointFluxPrincipal
    exact metricViscousProfileFlux_joint_slope_derivative scale hscale frame density prescribed 0 point
      (gradient representative point) (((actualSmooth _ mem).contDiffAt (hop.mem_nhds mem)).differentiableAt one_ne_zero)
  let actualSource := fun jet : SpatialPoint × (ℝ × SpatialPoint) =>
    rawSource jet.1 jet.2.2 - capillarity * density jet.1 * jet.2.1
  have hactualEquation (test : SpatialPoint → ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) test)
      (hcompact : HasCompactSupport test) (hsupport : tsupport test ⊆ ball center holderRadius) :
      (∑ row : SpatialIndex, ∫ point,
        flux point (gradient representative point) row * partialD row test point) =
        ∫ point, actualSource (point, (representative point, gradient representative point)) * test point := by
    have htest : IsTestFn region test := ⟨hsmooth, hcompact, hsupport.trans hholderRegion⟩
    have hsmall : ball center holderRadius ⊆ ball center (radius / 8) := ball_subset_ball hholderSmall
    have hgradientAE : vectorOfClasses (fun index => graph index.succ)
        =ᵐ[volume.restrict (ball center holderRadius)] gradient representative := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hholderRegion
        (vectorOfClasses_ae (fun index => graph index.succ)), ae_all_iff.mpr hpartialLocal]
        with point hvector hentries
      rw [hvector]
      ext index
      simpa only [PiLp.toLp_apply, gradient_coordinate_apply, ← partialD_eq_partialDerivative] using (hentries index).symm
    have hvalueLocal := ae_restrict_of_ae_restrict_of_subset hsmall hvalue
    have hsourceActual : forcing =ᵐ[volume.restrict (ball center holderRadius)]
        fun point => actualSource (point, (representative point, gradient representative point)) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hholderRegion hforcing,
        hgradientAE, hvalueLocal] with point hforcingAt hgradientAt hvalueAt
      simp only [actualSource, hforcingAt, hgradientAt, hvalueAt]
    have hterm (row : SpatialIndex) : IntegrableOn
        (fun point => flux point (vectorOfClasses (fun index => graph index.succ) point) row * partialD row test point)
        region volume := by
      have hmem : MemLp (fun point => flux point (vectorOfClasses (fun index => graph index.succ) point)) 2
          (volume.restrict region) := by
        apply (Lp.memLp (vectorOfClasses (fun index => graph index.succ))).of_le_mul
          (c := vectorLip) ((hfluxContinuous.comp_aestronglyMeasurable
            (continuous_id.aestronglyMeasurable.prodMk
              (Lp.aestronglyMeasurable (vectorOfClasses (fun index => graph index.succ))))))
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hpoint
        have hzero : flux point 0 = 0 :=
          metricViscousProfileFlux_zero scale hscale frame density prescribed 0 point
        let v := vectorOfClasses (fun index => graph index.succ) point
        have hh : ‖flux point v - flux point 0‖ ≤ vectorLip * ‖v - 0‖ :=
          hlipschitz point (ball_subset_closedBall hpoint) v 0
        rw [hzero, sub_zero, sub_zero] at hh
        exact hh
      exact (hmem.eval_piLp row).integrable_mul (htest.memLp_partialD row)
    have heqSmall : (∫ point in ball center holderRadius, inner ℝ
        (flux point (gradient representative point)) (gradient test point)) =
        ∫ point in ball center holderRadius, actualSource (point, (representative point, gradient representative point)) * test point := by
      calc
        _ = ∫ point in ball center holderRadius, inner ℝ
            (flux point (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point) :=
          integral_congr_ae (hgradientAE.mono fun point hpoint =>
            congrArg (fun v => inner ℝ (flux point v) (gradient test point)) hpoint.symm)
        _ = ∫ point in region, inner ℝ
            (flux point (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point) := by
          apply WeakComparison.setIntegral_eq_on_larger_domain hholderRegion
          intro p hp
          have hz := fderiv_of_notMem_tsupport ℝ (fun h => hp (hsupport h))
          simp only [gradient, hz, map_zero, inner_zero_right]
        _ = ∫ point in region, forcing point * test point := hcompleted test htest
        _ = ∫ point in ball center holderRadius, forcing point * test point := by
          symm
          apply WeakComparison.setIntegral_eq_on_larger_domain hholderRegion
          intro p hp
          rw [image_eq_zero_of_notMem_tsupport (fun h => hp (hsupport h)), mul_zero]
        _ = _ := integral_congr_ae (hsourceActual.mono fun point hpoint =>
          congrArg (fun v => v * test point) hpoint)
    have htermActual (row : SpatialIndex) : IntegrableOn
        (fun point => flux point (gradient representative point) row * partialD row test point)
        (ball center holderRadius) volume :=
      ((hterm row).mono_set hholderRegion).congr (hgradientAE.mono fun point hpoint =>
        congrArg (fun v => flux point v row * partialD row test point) hpoint)
    have hsum : (∑ row : SpatialIndex, ∫ point in ball center holderRadius,
        flux point (gradient representative point) row * partialD row test point) =
        ∫ point in ball center holderRadius, inner ℝ
          (flux point (gradient representative point)) (gradient test point) := by
      rw [← integral_finsetSum _ (fun row _ => htermActual row)]
      apply integral_congr_ae
      exact Eventually.of_forall fun point => by
        simp only [PiLp.inner_apply, Real.inner_apply, gradient_coordinate_apply, ← partialD_eq_partialDerivative]
    have hleft : (∑ row : SpatialIndex, ∫ point,
        flux point (gradient representative point) row * partialD row test point) =
        ∑ row : SpatialIndex, ∫ point in ball center holderRadius,
          flux point (gradient representative point) row * partialD row test point := by
      apply Finset.sum_congr rfl
      intro row _
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro point hpoint
      have hderivative := fderiv_of_notMem_tsupport ℝ (fun h => hpoint (hsupport h))
      simp only [partialD, partialDerivative, hderivative, ContinuousLinearMap.zero_apply, mul_zero]
    rw [hleft, hsum, heqSmall]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    rw [image_eq_zero_of_notMem_tsupport (fun h => hp (hsupport h)), mul_zero]
  obtain ⟨commonRadius, hcommon, hcommonHolder, hcommonInside,
      commonExponent, hcommonExponent, hcommonOne, hprescribedCommon, hscalarCommon⟩ :=
    exists_common_gradient_holder_ball prescribed representative (ball center holderRadius)
      isOpen_ball center (mem_ball_self hholderRadius) holderRadius hholderRadius
      prescribedHolderConstant holderConstant prescribedExponent exponent hprescribedExponent hexponent
      (hprescribedHolder.mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall hholderOuter.le))) hholder
  have hcommonSubset : ball center commonRadius ⊆ ball center holderRadius :=
    ball_subset_closedBall.trans hcommonInside
  obtain ⟨coefficientRadius, hcoefficientRadius, hcoefficientCommon, hcoefficientInside,
      coefficientConstant, hprincipalHolder, hforcingHolder⟩ :=
    exists_profile_joint_flux_holder scale hscale matrix tensor density prescribed representative
      (ball center commonRadius) isOpen_ball
      (hopenMatrix.mono (hcommonSubset.trans hholderRegion))
      (hopenTensor.mono (hcommonSubset.trans hholderRegion))
      (hopenDensity.mono (hcommonSubset.trans hholderRegion))
      (hopenPrescribed.mono (hcommonSubset.trans hholderRegion))
      (hholderC1.mono hcommonSubset)
      (fun point hp => hpositive point (ball_subset_closedBall (hholderRegion (hcommonSubset hp))))
      prescribedHolderConstant holderConstant commonExponent hcommonExponent hcommonOne
      (hprescribedCommon.mono ball_subset_closedBall) (hscalarCommon.mono ball_subset_closedBall)
      center (mem_ball_self hcommon) commonRadius hcommon capillarity
  have hcoefficientSubset : ball center coefficientRadius ⊆ ball center holderRadius :=
    (ball_subset_closedBall.trans hcoefficientInside).trans hcommonSubset
  have hcoefficientOuter : ball center coefficientRadius ⊆ region := hcoefficientSubset.trans hholderRegion
  let smallHessian := fun row direction => ((Lp.memLp (hessian row direction)).mono_measure
    (Measure.restrict_mono hcoefficientSubset le_rfl)).toLp (hessian row direction)
  have hsmallHessian (row direction : SpatialIndex) : (smallHessian row direction : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball center coefficientRadius)] hessian row direction := MemLp.coeFn_toLp _
  have hsmallWeak (row : SpatialIndex) : HasWeakGradOn (ball center coefficientRadius)
      (partialD row representative) (fun direction => smallHessian row direction) :=
    ((hweakRepresentative row).mono hcoefficientSubset).congr_ae EventuallyEq.rfl
      (fun direction => (hsmallHessian row direction).symm)
  have hsmallFlux : ContDiffOn ℝ 1 (Function.uncurry flux)
      (ball center coefficientRadius ×ˢ (univ : Set SpatialPoint)) := by
    exact actualSmooth.mono (Set.prod_mono hcoefficientOuter Subset.rfl)
  have hsmallSource : ContinuousOn (fun point => actualSource
      (point, (representative point, gradient representative point))) (ball center coefficientRadius) := by
    simpa only [actualSource, rawSource, frame, Function.uncurry] using
      metricProfileSource_firstJet_continuousOn scale hscale matrix tensor density prescribed representative
        (ball center coefficientRadius) isOpen_ball
        (hopenMatrix.mono hcoefficientOuter) (hopenTensor.mono hcoefficientOuter)
        (hopenDensity.mono hcoefficientOuter) (hopenPrescribed.mono hcoefficientOuter)
        (hholderC1.mono hcoefficientSubset)
        (fun point hp => hpositive point (ball_subset_closedBall (hcoefficientOuter hp))) capillarity
  obtain ⟨innerRadius, hinner, hinnerSmall, hC2⟩ := exists_C2_ball_of_C1_joint_flux
    center coefficientRadius hcoefficientRadius representative (hholderC1.mono hcoefficientSubset)
    smallHessian
    (fun direction => (hpartialLp direction).mono_measure (Measure.restrict_mono hcoefficientSubset le_rfl))
    hsmallWeak coefficientConstant commonExponent hcommonExponent (Function.uncurry flux)
    (fun point => actualSource (point, (representative point, gradient representative point)))
    hsmallFlux hsmallSource
    (by rw [hfluxEq]; exact hprincipalHolder.mono ball_subset_closedBall)
    (fun direction => by
      rw [hfluxEq]
      exact (hforcingHolder direction).mono ball_subset_closedBall)
    (fun point hpoint => by
      rw [hjointDerivative point (hcoefficientOuter hpoint)]
      exact metricProfileSlopeDerivative_symmetric scale hscale frame density prescribed 0 point (gradient representative point))
    (fun point hpoint => by
      obtain ⟨lower, hlower, hbound⟩ := exists_metric_profile_bounded_slope_ellipticity
        matrix density prescribed hmatrix hdensity hprescribed hsemidefinite (closedBall center radius)
        (isCompact_closedBall center radius) ⟨center, mem_closedBall_self hradius.le⟩ hpositive
        (fun current hcurrent => hdensityLower.trans_le (hdensityPositive current hcurrent))
        scale hscale ‖gradient representative point‖ (norm_nonneg _)
      refine ⟨lower, hlower, ?_⟩
      intro vector
      rw [hjointDerivative point (hcoefficientOuter hpoint), real_inner_comm]
      have h := hbound 0 (by norm_num) point (ball_subset_closedBall (hcoefficientOuter hpoint))
        (gradient representative point) le_rfl vector
      rwa [(hasFDerivAt_metricViscousProfileFlux scale hscale frame density prescribed 0 point
        (gradient representative point)).fderiv] at h)
    (fun test hsmooth hcompact hsupport => hactualEquation test hsmooth hcompact
      (hsupport.trans hcoefficientSubset))
  have hinnerHolder : innerRadius < holderRadius :=
    (hinnerSmall.trans hcoefficientCommon).trans hcommonHolder
  have hfinalSmall : ball center innerRadius ⊆ ball center (radius / 8) :=
    (ball_subset_ball hinnerHolder.le).trans (ball_subset_ball hholderSmall)
  exact ⟨representative, innerRadius, hinner, hinnerHolder.trans hholderOuter, hC2,
    ae_restrict_of_ae_restrict_of_subset hfinalSmall hvalue,
    fun direction => ae_restrict_of_ae_restrict_of_subset hfinalSmall (hpartial direction)⟩

end

end JSPPenrose.CoupledWarp
