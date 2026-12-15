module

public import JSPPenrose.MetricProfileLocalC1
public import JSPPenrose.MetricProfilePrincipal
public import JSPPenrose.CoupledSpatialFluxSmooth
public import JSPPenrose.JointFluxC2
public import JSPPenrose.CoordinateWeakHessian
public import JSPPenrose.FiniteGradientHolder

/-! Interior C2 regularity of the same weak solution of the actual metric profile equation. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff RealInnerProductSpace Topology NNReal MatrixOrder Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NonlinearEvans JSPPenrose.VectorWeakChain

private theorem metric_profile_local_bounds
    (center : SpatialPoint) (radius : ℝ)
    (matrix : SpatialPoint → CovariantTensor) (hmatrix : Continuous matrix)
    (hsemidefinite : ∀ point, (matrix point).PosSemidef)
    (density prescribed : SpatialPoint → ℝ) (hdensity : Continuous density)
    (hmatrixC1 : ContDiffOn ℝ 1 matrix (closedBall center radius))
    (hdensityC1 : ContDiffOn ℝ 1 density (closedBall center radius))
    (hprescribedC1 : ContDiffOn ℝ 1 prescribed (closedBall center radius))
    (hpositive : ∀ point ∈ closedBall center radius, (matrix point).PosDef)
    (densityLower matrixLower : ℝ) (hdensityLower : 0 < densityLower)
    (hmatrixLower : 0 < matrixLower)
    (hdensityPositive : ∀ point ∈ closedBall center radius, densityLower ≤ density point)
    (hmatrixCoercive : ∀ point ∈ closedBall center radius, ∀ vector : SpatialPoint,
      matrixLower * ‖vector‖ ^ 2 ≤ inner ℝ vector (Elliptic.matrixCLM (matrix point) vector))
    (scale : ℝ) (hscale : 0 < scale) (viscosity : ℝ) (hviscosity : 0 < viscosity) :
    let flux := metricViscousProfileFlux scale hscale
      (fun point => positiveMatrixFrame (matrix point)) density prescribed viscosity
    ∃ ellipticity vectorLip spatialLip : ℝ,
      0 < ellipticity ∧ 0 ≤ vectorLip ∧ 0 ≤ spatialLip ∧
      (∀ point ∈ closedBall center radius, ∀ first second,
        ellipticity * ‖first - second‖ ^ 2 ≤ inner ℝ (flux point first - flux point second) (first - second)) ∧
      (∀ point ∈ closedBall center radius, ∀ first second,
        ‖flux point first - flux point second‖ ≤ vectorLip * ‖first - second‖) ∧
      ∀ first ∈ closedBall center radius, ∀ second ∈ closedBall center radius, ∀ vector,
        ‖flux first vector - flux second vector‖ ≤ spatialLip * ‖first - second‖ * ‖vector‖ := by
  let frame := fun point => positiveMatrixFrame (matrix point)
  have hframe : Continuous frame := positiveMatrixFrame_continuous matrix hmatrix hsemidefinite
  obtain ⟨rawFrameBound, hrawFrameBound⟩ := (isCompact_closedBall center radius).exists_bound_of_continuousOn
    hframe.continuousOn
  obtain ⟨rawDensityBound, hrawDensityBound⟩ := (isCompact_closedBall center radius).exists_bound_of_continuousOn
    hdensity.continuousOn
  let frameBound := max rawFrameBound 0
  let densityBound := max rawDensityBound 0
  have hframeBound : 0 ≤ frameBound := le_max_right _ _
  have hdensityBound : 0 ≤ densityBound := le_max_right _ _
  have hframeNorm (point : SpatialPoint) (hpoint : point ∈ closedBall center radius) : ‖frame point‖ ≤ frameBound :=
    (hrawFrameBound point hpoint).trans (le_max_left _ _)
  have hdensityNorm (point : SpatialPoint) (hpoint : point ∈ closedBall center radius) : |density point| ≤ densityBound := by
    simpa only [Real.norm_eq_abs] using (hrawDensityBound point hpoint).trans (le_max_left _ _)
  obtain ⟨spatialLip, hspatialLip, hspatialBound⟩ := exists_metric_viscous_spatial_bound
    matrix density prescribed (closedBall center radius) (isCompact_closedBall center radius)
    (convex_closedBall center radius) hmatrixC1 hdensityC1 hprescribedC1 hpositive
    matrixLower hmatrixLower hmatrixCoercive scale viscosity hscale hviscosity.le
  refine ⟨densityLower * viscosity * matrixLower,
    densityBound * (Real.exp 1 + |viscosity|) * frameBound ^ 2, spatialLip,
    mul_pos (mul_pos hdensityLower hviscosity) hmatrixLower, by positivity,
    hspatialLip, ?_, ?_, ?_⟩
  · intro point hpoint first second
    apply metricViscousProfileFlux_strongly_monotone scale hscale frame density prescribed
      viscosity densityLower matrixLower hviscosity.le hdensityLower.le point (hdensityPositive point hpoint)
    intro vector
    change matrixLower * ‖vector‖ ^ 2 ≤ ‖positiveMatrixFrame (matrix point) vector‖ ^ 2
    rw [positiveMatrixFrame_norm_sq (matrix point) (hsemidefinite point)]
    exact hmatrixCoercive point hpoint vector
  · intro point hpoint first second
    exact metricViscousProfileFlux_lipschitz_bound scale hscale frame density prescribed viscosity
      frameBound densityBound hframeBound hdensityBound point
      (hframeNorm point hpoint) (hdensityNorm point hpoint) first second
  · exact hspatialBound viscosity hviscosity.le le_rfl

private theorem weak_hessian_of_nonlinear_tests
    (center : SpatialPoint) (radius innerRadius : ℝ)
    (hinner : 0 < innerRadius) (hradii : innerRadius < radius)
    (flux : SpatialPoint → SpatialPoint → SpatialPoint)
    (hflux : Measurable (Function.uncurry flux))
    (ellipticity vectorLip spatialLip : ℝ) (hellipticity : 0 < ellipticity)
    (hvectorLip : 0 ≤ vectorLip) (hspatialLip : 0 ≤ spatialLip)
    (hzero : ∀ point ∈ closedBall center radius, flux point 0 = 0)
    (hmonotone : ∀ point ∈ closedBall center radius, ∀ first second,
      ellipticity * ‖first - second‖ ^ 2 ≤ inner ℝ (flux point first - flux point second) (first - second))
    (hlipschitz : ∀ point ∈ closedBall center radius, ∀ first second,
      ‖flux point first - flux point second‖ ≤ vectorLip * ‖first - second‖)
    (hspatial : ∀ first ∈ closedBall center radius, ∀ second ∈ closedBall center radius, ∀ vector,
      ‖flux first vector - flux second vector‖ ≤ spatialLip * ‖first - second‖ * ‖vector‖)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (forcing : L2D (ball center radius))
    (hequation : ∀ test : SpatialPoint → ℝ, IsTestFn (ball center radius) test →
      (∫ point in ball center radius,
        inner ℝ (flux point (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) =
        ∫ point in ball center radius, forcing point * test point) :
    ∃ hessian : SpatialIndex → SpatialIndex → L2D (ball center innerRadius),
      ∀ row, HasWeakGradOn (ball center innerRadius) (graph row.succ)
        (fun direction => hessian row direction) := by
  let region := ball center radius
  have hfluxLp (current : H1amb region) : MemLp
      (fun point => flux point (vectorOfClasses (fun index => current index.succ) point))
      2 (volume.restrict region) := by
    apply (Lp.memLp (vectorOfClasses (fun index => current index.succ))).of_le_mul
      (c := vectorLip) ((hflux.comp (measurable_id.prodMk
        (Lp.stronglyMeasurable (vectorOfClasses (fun index => current index.succ))).measurable)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hpoint
    simpa only [Function.comp_apply, Function.uncurry_apply_pair, id_eq,
      hzero point (ball_subset_closedBall hpoint), sub_zero] using
      hlipschitz point (ball_subset_closedBall hpoint) (vectorOfClasses (fun index => current index.succ) point) 0
  let components := fun index => ((hfluxLp graph).eval_piLp index).toLp
    (fun point => flux point (vectorOfClasses (fun index => graph index.succ) point) index)
  have hcomponents (index : SpatialIndex) : components index =ᵐ[volume.restrict region]
      fun point => flux point (vectorOfClasses (fun index => graph index.succ) point) index :=
    ((hfluxLp graph).eval_piLp index).coeFn_toLp
  have htests (test : SpatialPoint → ℝ) (htest : IsTestFn region test) :
      (∑ index, ∫ point in region, components index point * partialD index test point) =
        ∫ point in region, forcing point * test point := by
    calc
      _ = ∫ point in region, ∑ index : SpatialIndex, components index point * partialD index test point :=
        (integral_finsetSum _ (fun index _ =>
          (Lp.memLp (components index)).integrable_mul (htest.memLp_partialD index))).symm
      _ = ∫ point in region, inner ℝ
          (flux point (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr hcomponents] with point hpoint
        simp only [hpoint, PiLp.inner_apply, Real.inner_apply, gradient_coordinate_apply,
          partialD, partialDerivative, spatialDirection]
      _ = _ := hequation test htest
  have hcompleted (test : H01 region) :
      (∫ point in region, inner ℝ (flux point (vectorOfClasses (fun index => graph index.succ) point))
        (vectorOfClasses (fun index => (test : H1amb region) index.succ) point)) =
      inner ℝ forcing ((test : H1amb region) 0) := by
    have h := JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet.flux_identity_on_H01_of_tests
      components forcing htests test.property
    rw [← vectorOfClasses_inner, L2.inner_def] at h
    refine (integral_congr_ae ?_).trans h
    filter_upwards [vectorOfClasses_ae components, ae_all_iff.mpr hcomponents] with point hvector hentries
    rw [hvector]
    congr 1
    ext index
    exact (hentries index).symm
  apply exists_weak_hessian_on_inner_ball center radius innerRadius hinner hradii graph
  intro compact hcompact hinside
  exact exists_second_weak_derivatives_of_nonlinear_flux center radius flux
    ellipticity vectorLip spatialLip hellipticity hvectorLip hspatialLip
    hzero hmonotone hlipschitz hspatial (fun current => (hfluxLp current).aestronglyMeasurable)
    graph hgraph forcing hcompleted hcompact hinside

theorem exists_metric_profile_C2_representative
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (matrix tensor : SpatialPoint → CovariantTensor) (hmatrix : Continuous matrix)
    (htensor : Continuous tensor) (hsemidefinite : ∀ point, (matrix point).PosSemidef)
    (density prescribed : SpatialPoint → ℝ) (hdensity : Continuous density)
    (hprescribed : Continuous prescribed) (hgradient : Continuous (gradient prescribed))
    (hmatrixSmooth : ContDiffOn ℝ ∞ matrix (closedBall center radius))
    (htensorSmooth : ContDiffOn ℝ ∞ tensor (closedBall center radius))
    (hdensitySmooth : ContDiffOn ℝ ∞ density (closedBall center radius))
    (hprescribedSmooth : ContDiffOn ℝ ∞ prescribed (closedBall center radius))
    (hpositive : ∀ point ∈ closedBall center radius, (matrix point).PosDef)
    (densityLower matrixLower : ℝ) (hdensityLower : 0 < densityLower)
    (hmatrixLower : 0 < matrixLower)
    (hdensityPositive : ∀ point ∈ closedBall center radius, densityLower ≤ density point)
    (hmatrixCoercive : ∀ point ∈ closedBall center radius, ∀ vector : SpatialPoint,
      matrixLower * ‖vector‖ ^ 2 ≤ inner ℝ vector (Elliptic.matrixCLM (matrix point) vector))
    (scale : ℝ) (hscale : 0 < scale) (viscosity capillarity : ℝ) (hviscosity : 0 < viscosity)
    (sourceBound heightBound : ℝ) (hsourceBound : 0 ≤ sourceBound) (hheightBound : 0 ≤ heightBound)
    (hsourceNorm : ∀ point vector, |metricProfileSource scale hscale
      (fun other => positiveMatrixFrame (matrix other)) density prescribed
      (fun other => CoordinateInitialData.matrixForm (tensor other)) (gradient prescribed) point vector| ≤ sourceBound)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (hheight : ∀ᵐ point ∂volume.restrict (ball center radius), |graph 0 point| ≤ heightBound)
    (hequation : ∀ test : SpatialPoint → ℝ, IsTestFn (ball center radius) test →
      (∫ point in ball center radius, inner ℝ
        (metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame (matrix other))
          density prescribed viscosity point (vectorOfClasses (fun index => graph index.succ) point))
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
  let flux := metricViscousProfileFlux scale hscale frame density prescribed viscosity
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
  have hprescribedC1 : ContDiffOn ℝ 1 prescribed (closedBall center radius) :=
    hprescribedSmooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  obtain ⟨representative, hC1, hvalue, hpartial, hpartialHolder⟩ :=
    exists_metric_profile_C1_representative center radius hradius matrix hmatrix hsemidefinite
      density prescribed hdensity hprescribed hmatrixC1 hdensityC1 hprescribedC1 hpositive
      densityLower matrixLower hdensityLower hmatrixLower hdensityPositive hmatrixCoercive
      scale hscale viscosity capillarity hviscosity rawSource hsourceContinuous
      sourceBound heightBound hsourceBound hheightBound hsourceNorm graph hgraph hheight hequation
  obtain ⟨holderRadius, hholderRadius, hholderSmall, exponent, hexponent, hexponentOne,
    holderConstant, hholder⟩ := exists_gradient_holder_of_partial_bounds center
      (by linarith : 0 < radius / 8) representative hpartialHolder
  have hholderOuter : holderRadius < radius := lt_of_le_of_lt hholderSmall (by linarith)
  have hholderRegion : ball center holderRadius ⊆ region := ball_subset_ball hholderOuter.le
  have hholderC1 : ContDiffOn ℝ 1 representative (ball center holderRadius) :=
    hC1.mono (ball_subset_ball hholderSmall)
  have hfluxContinuous : Continuous (Function.uncurry flux) :=
    metricViscousProfileFlux_continuous scale hscale frame hframe density prescribed hdensity hprescribed viscosity
  obtain ⟨ellipticity, vectorLip, spatialLip, hellipticity, hvectorLip, hspatialLip,
    hmonotone, hlipschitz, hspatial⟩ := metric_profile_local_bounds center radius matrix hmatrix hsemidefinite
      density prescribed hdensity hmatrixC1 hdensityC1 hprescribedC1 hpositive
      densityLower matrixLower hdensityLower hmatrixLower hdensityPositive hmatrixCoercive scale hscale viscosity hviscosity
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
        (vectorOfClasses (fun index => graph index.succ))).mono fun point hpoint =>
          congrArg (fun t => t * test point) hpoint)
    have hvalueProduct : IntegrableOn (fun point => density point * graph 0 point * test point) region volume :=
      ((Lp.memLp weightedValue).integrable_mul htest.memLp).congr
        ((BoundedL2Multiplier.scalar_ae density hdensity.aestronglyMeasurable densityBound hdensityAE (graph 0)).mono
          fun point hpoint => congrArg (fun t => t * test point) hpoint)
    calc
      _ = (∫ point in region,
          rawSource point (vectorOfClasses (fun index => graph index.succ) point) * test point) -
          capillarity * (∫ point in region, density point * graph 0 point * test point) := by
        exact eq_sub_of_add_eq (hequation test htest)
      _ = ∫ point in region, forcing point * test point := by
        rw [← integral_const_mul capillarity,
          ← integral_sub hsourceProduct (hvalueProduct.const_mul capillarity)]
        apply integral_congr_ae
        filter_upwards [hforcing] with point hpoint
        rw [hpoint]
        ring
  obtain ⟨hessian, hweakHessian⟩ := weak_hessian_of_nonlinear_tests center radius holderRadius
    hholderRadius hholderOuter flux hfluxContinuous.measurable ellipticity vectorLip spatialLip
    hellipticity hvectorLip hspatialLip
    (fun point _ => metricViscousProfileFlux_zero scale hscale frame density prescribed viscosity point)
    hmonotone hlipschitz hspatial graph hgraph forcing hcompleted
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
  have hopenPrescribed : ContDiffOn ℝ ∞ prescribed region := hprescribedSmooth.mono ball_subset_closedBall
  have hfluxSmooth := metricViscousProfileFlux_contDiffOn scale hscale matrix density prescribed region
    isOpen_ball hopenMatrix hopenDensity hopenPrescribed (fun point hpoint => hpositive point (ball_subset_closedBall hpoint)) viscosity
  have hsourceSmooth := metricProfileSource_firstJet_contDiffOn scale hscale matrix tensor density prescribed region
    isOpen_ball hopenMatrix hopenTensor hopenDensity hopenPrescribed
    (fun point hpoint => hpositive point (ball_subset_closedBall hpoint)) capillarity
  have fluxDiff (x w : SpatialPoint) (hx : x ∈ region) :
      DifferentiableAt ℝ (Function.uncurry flux) (x,w) := by
    have hpt : (x,w) ∈ region ×ˢ (univ : Set SpatialPoint) := ⟨hx, mem_univ _⟩
    have hop : IsOpen (region ×ˢ (univ : Set SpatialPoint)) :=
      (show IsOpen region from isOpen_ball).prod isOpen_univ
    have hs : ContDiffAt ℝ ∞ (Function.uncurry flux) (x,w) :=
      (hfluxSmooth (x,w) hpt).contDiffAt (hop.mem_nhds hpt)
    exact hs.differentiableAt (by simp)
  have hjointDerivative (point : SpatialPoint) (hpoint : point ∈ region) :
      jointFluxPrincipal (Function.uncurry flux) representative point =
        metricProfileSlopeDerivative scale hscale frame density prescribed viscosity point (gradient representative point) := by
    unfold jointFluxPrincipal
    exact metricViscousProfileFlux_joint_slope_derivative scale hscale frame density prescribed viscosity point
      (gradient representative point) (fluxDiff point (gradient representative point) hpoint)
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
          metricViscousProfileFlux_zero scale hscale frame density prescribed viscosity point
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
  obtain ⟨innerRadius, hinner, hinnerSmall, hC2⟩ := exists_C2_ball_of_joint_flux center holderRadius hholderRadius
    representative hholderC1 hessian hpartialLp hweakRepresentative holderConstant exponent hexponent hexponentOne
    hholder (Function.uncurry flux) actualSource
    (hfluxSmooth.mono (fun pair hpair => ⟨hholderRegion hpair.1, hpair.2⟩))
    (hsourceSmooth.mono (fun pair hpair => ⟨hholderRegion hpair.1, hpair.2⟩))
    (fun point hpoint => by
      rw [hjointDerivative point (hholderRegion hpoint)]
      exact metricProfileSlopeDerivative_symmetric scale hscale frame density prescribed viscosity point (gradient representative point))
    (fun point hpoint => by
      refine ⟨densityLower * viscosity * matrixLower, mul_pos (mul_pos hdensityLower hviscosity) hmatrixLower, ?_⟩
      intro vector
      rw [hjointDerivative point (hholderRegion hpoint), real_inner_comm]
      apply metricProfileSlopeDerivative_coercive scale hscale frame density prescribed viscosity densityLower matrixLower
        hviscosity.le hdensityLower.le point (gradient representative point)
        (hdensityPositive point (ball_subset_closedBall (hholderRegion hpoint)))
      intro value
      change matrixLower * ‖value‖ ^ 2 ≤ ‖positiveMatrixFrame (matrix point) value‖ ^ 2
      rw [positiveMatrixFrame_norm_sq (matrix point) (hsemidefinite point)]
      exact hmatrixCoercive point (ball_subset_closedBall (hholderRegion hpoint)) value)
    hactualEquation
  have hfinalSmall : ball center innerRadius ⊆ ball center (radius / 8) :=
    (ball_subset_ball hinnerSmall.le).trans (ball_subset_ball hholderSmall)
  exact ⟨representative, innerRadius, hinner, hinnerSmall.trans hholderOuter, hC2,
    ae_restrict_of_ae_restrict_of_subset hfinalSmall hvalue,
    fun direction => ae_restrict_of_ae_restrict_of_subset hfinalSmall (hpartial direction)⟩

end

end JSPPenrose.CoupledWarp
