module

public import JSPPenrose.MetricProfileLocalC1
public import JSPPenrose.MetricProfileEllipticExtension

/-! An actual bounded-gradient zero-viscosity weak solution has the original local C1 representative. -/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Topology NNReal MatrixOrder Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NonlinearEvans

theorem zero_profile_local_bounds
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (matrix : SpatialPoint → CovariantTensor) (hmatrix : Continuous matrix)
    (hsemidefinite : ∀ point, (matrix point).PosSemidef)
    (density prescribed : SpatialPoint → ℝ) (hdensity : Continuous density)
    (hprescribed : Continuous prescribed)
    (hmatrixC1 : ContDiffOn ℝ 1 matrix (closedBall center radius))
    (hdensityC1 : ContDiffOn ℝ 1 density (closedBall center radius))
    (hprescribedC1 : ContDiffOn ℝ 1 prescribed (closedBall center radius))
    (hpositive : ∀ point ∈ closedBall center radius, (matrix point).PosDef)
    (densityLower matrixLower : ℝ) (hdensityLower : 0 < densityLower)
    (hmatrixLower : 0 < matrixLower)
    (hdensityPositive : ∀ point ∈ closedBall center radius, densityLower ≤ density point)
    (hmatrixCoercive : ∀ point ∈ closedBall center radius, ∀ vector : SpatialPoint,
      matrixLower * ‖vector‖ ^ 2 ≤ inner ℝ vector (Elliptic.matrixCLM (matrix point) vector))
    (scale : ℝ) (hscale : 0 < scale) (slopeBound : ℝ) (hslopeBound : 0 ≤ slopeBound) :
    let flux := metricProfileEllipticExtension scale hscale
      (fun point => positiveMatrixFrame (matrix point)) density prescribed slopeBound
    ∃ ellipticity vectorLip spatialLip : ℝ,
      0 < ellipticity ∧ 0 ≤ vectorLip ∧ 0 ≤ spatialLip ∧
      (∀ point ∈ closedBall center radius, ∀ first second,
        ellipticity * ‖first - second‖ ^ 2 ≤ inner ℝ (flux point first - flux point second) (first - second)) ∧
      (∀ point ∈ closedBall center radius, ∀ first second,
        ‖flux point first - flux point second‖ ≤ vectorLip * ‖first - second‖) ∧
      ∀ first ∈ closedBall center radius, ∀ second ∈ closedBall center radius, ∀ vector,
        ‖flux first vector - flux second vector‖ ≤ spatialLip * ‖first - second‖ * ‖vector‖ := by
  let controlled := closedBall center radius
  let frame := fun point => positiveMatrixFrame (matrix point)
  let flux := metricProfileEllipticExtension scale hscale frame density prescribed slopeBound
  have hframe : Continuous frame := positiveMatrixFrame_continuous matrix hmatrix hsemidefinite
  obtain ⟨rawFrameBound, hrawFrameBound⟩ := (isCompact_closedBall center radius).exists_bound_of_continuousOn
    hframe.continuousOn
  obtain ⟨rawDensityBound, hrawDensityBound⟩ := (isCompact_closedBall center radius).exists_bound_of_continuousOn
    hdensity.continuousOn
  let frameBound := max rawFrameBound 0
  let densityBound := max rawDensityBound 0
  have hframeBound : 0 ≤ frameBound := le_max_right _ _
  have hdensityBound : 0 ≤ densityBound := le_max_right _ _
  have hframeNorm (point : SpatialPoint) (hpoint : point ∈ controlled) : ‖frame point‖ ≤ frameBound :=
    (hrawFrameBound point hpoint).trans (le_max_left _ _)
  have hdensityNorm (point : SpatialPoint) (hpoint : point ∈ controlled) : |density point| ≤ densityBound := by
    simpa only [Real.norm_eq_abs] using (hrawDensityBound point hpoint).trans (le_max_left _ _)
  obtain ⟨ellipticity, hellipticity, hmonotone⟩ := exists_metricProfileEllipticExtension_ellipticity
    matrix density prescribed hmatrix hdensity hprescribed hsemidefinite controlled
    (isCompact_closedBall center radius) ⟨center, mem_closedBall_self hradius.le⟩ hpositive
    (fun point hpoint => hdensityLower.trans_le (hdensityPositive point hpoint))
    scale hscale slopeBound hslopeBound
  obtain ⟨tailLip, htailLip, htail⟩ := exists_radialSlopeTail_lipschitz slopeBound
  let vectorLip := densityBound * (Real.exp 1 + |(0 : ℝ)|) * frameBound ^ 2 + tailLip
  have hvectorLip : 0 ≤ vectorLip := by dsimp only [vectorLip]; positivity
  obtain ⟨spatialLip, hspatialLip, hspatialBound⟩ := exists_metric_viscous_spatial_bound
    matrix density prescribed controlled (isCompact_closedBall center radius) (convex_closedBall center radius)
    hmatrixC1 hdensityC1 hprescribedC1 hpositive matrixLower hmatrixLower hmatrixCoercive
    scale 0 hscale (by norm_num)
  have hlipschitz (point : SpatialPoint) (hpoint : point ∈ controlled) (first second : SpatialPoint) :
      ‖flux point first - flux point second‖ ≤ vectorLip * ‖first - second‖ :=
    metricProfileEllipticExtension_lipschitz_bound scale hscale frame density prescribed slopeBound
      tailLip htail frameBound densityBound hframeBound hdensityBound point
      (hframeNorm point hpoint) (hdensityNorm point hpoint) first second
  have hspatial (first : SpatialPoint) (hfirst : first ∈ controlled)
      (second : SpatialPoint) (hsecond : second ∈ controlled) (value : SpatialPoint) :
      ‖flux first value - flux second value‖ ≤ spatialLip * ‖first - second‖ * ‖value‖ := by
    change ‖metricProfileEllipticExtension scale hscale frame density prescribed slopeBound first value -
      metricProfileEllipticExtension scale hscale frame density prescribed slopeBound second value‖ ≤ _
    rw [metricProfileEllipticExtension_spatial_difference]
    exact hspatialBound 0 (by norm_num) le_rfl first hfirst second hsecond value
  exact ⟨ellipticity, vectorLip, spatialLip, hellipticity, hvectorLip, hspatialLip,
    hmonotone, hlipschitz, hspatial⟩

theorem exists_zero_viscosity_profile_C1_representative
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (matrix : SpatialPoint → CovariantTensor) (hmatrix : Continuous matrix)
    (hsemidefinite : ∀ point, (matrix point).PosSemidef)
    (density prescribed : SpatialPoint → ℝ) (hdensity : Continuous density)
    (hprescribed : Continuous prescribed)
    (hmatrixC1 : ContDiffOn ℝ 1 matrix (closedBall center radius))
    (hdensityC1 : ContDiffOn ℝ 1 density (closedBall center radius))
    (hprescribedC1 : ContDiffOn ℝ 1 prescribed (closedBall center radius))
    (hpositive : ∀ point ∈ closedBall center radius, (matrix point).PosDef)
    (densityLower matrixLower : ℝ) (hdensityLower : 0 < densityLower)
    (hmatrixLower : 0 < matrixLower)
    (hdensityPositive : ∀ point ∈ closedBall center radius, densityLower ≤ density point)
    (hmatrixCoercive : ∀ point ∈ closedBall center radius, ∀ vector : SpatialPoint,
      matrixLower * ‖vector‖ ^ 2 ≤ inner ℝ vector (Elliptic.matrixCLM (matrix point) vector))
    (scale : ℝ) (hscale : 0 < scale)
    (capillarity slopeBound : ℝ) (hslopeBound : 0 ≤ slopeBound)
    (source : SpatialPoint → SpatialPoint → ℝ)
    (hsource : Continuous (fun pair : SpatialPoint × SpatialPoint => source pair.1 pair.2))
    (sourceBound heightBound : ℝ) (hsourceBound : 0 ≤ sourceBound) (hheightBound : 0 ≤ heightBound)
    (hsourceNorm : ∀ point vector, |source point vector| ≤ sourceBound)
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
        ∫ point in ball center radius,
          source point (vectorOfClasses (fun index => graph index.succ) point) * test point) :
    ∃ representative : SpatialPoint → ℝ,
      ContDiffOn ℝ 1 representative (ball center (radius / 8)) ∧
      (representative =ᵐ[volume.restrict (ball center (radius / 8))] graph 0) ∧
      (∀ direction, (fun point => partialD direction representative point)
        =ᵐ[volume.restrict (ball center (radius / 8))] graph direction.succ) ∧
      ∀ direction, ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
        ∀ x ∈ ball center (radius / 8), ∀ y ∈ ball center (radius / 8),
          |partialD direction representative y - partialD direction representative x| ≤
            constant * dist y x ^ exponent := by
  let domain := ball center radius
  let controlled := closedBall center radius
  let frame := fun point => positiveMatrixFrame (matrix point)
  let flux := metricProfileEllipticExtension scale hscale frame density prescribed slopeBound
  let vector := vectorOfClasses (fun index => graph index.succ)
  letI : IsFiniteMeasure (volume.restrict domain) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono ball_subset_closedBall).trans_lt
      (isCompact_closedBall center radius).measure_lt_top⟩
  have hframe : Continuous frame := positiveMatrixFrame_continuous matrix hmatrix hsemidefinite
  obtain ⟨ellipticity, vectorLip, spatialLip, hellipticity, hvectorLip, hspatialLip,
    hmonotone, hlipschitz, hspatial⟩ := zero_profile_local_bounds center radius hradius matrix hmatrix
    hsemidefinite density prescribed hdensity hprescribed hmatrixC1 hdensityC1 hprescribedC1 hpositive
    densityLower matrixLower hdensityLower hmatrixLower hdensityPositive hmatrixCoercive scale hscale slopeBound hslopeBound
  obtain ⟨rawDensityBound, hrawDensityBound⟩ := (isCompact_closedBall center radius).exists_bound_of_continuousOn
    hdensity.continuousOn
  let densityBound := max rawDensityBound 0
  have hdensityBound : 0 ≤ densityBound := le_max_right _ _
  have hdensityNorm (point : SpatialPoint) (hpoint : point ∈ controlled) : |density point| ≤ densityBound := by
    simpa only [Real.norm_eq_abs] using (hrawDensityBound point hpoint).trans (le_max_left _ _)
  have hflux : Continuous (Function.uncurry flux) :=
    metricProfileEllipticExtension_continuous scale hscale frame hframe density prescribed hdensity hprescribed slopeBound
  have hfluxAE : ∀ᵐ point ∂volume.restrict domain,
      flux point (vector point) = metricViscousProfileFlux scale hscale frame density prescribed 0 point (vector point) := by
    filter_upwards [hslope] with point hpoint
    exact metricProfileEllipticExtension_eq scale hscale frame density prescribed slopeBound hslopeBound
      point (vector point) hpoint
  have hdensityAE : ∀ᵐ point ∂volume.restrict domain, ‖density point‖ ≤ densityBound := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hpoint
    exact hdensityNorm point (ball_subset_closedBall hpoint)
  let weightedValue := BoundedL2Multiplier.scalar density hdensity.aestronglyMeasurable
    densityBound hdensityAE (graph 0)
  let sourceClass := BoundedL2Superposition.lift source hsource sourceBound hsourceNorm vector
  let forcing : L2D domain := sourceClass - capillarity • weightedValue
  let forcingBound := sourceBound + |capillarity| * densityBound * heightBound
  have hforcingBound : 0 ≤ forcingBound := by dsimp only [forcingBound]; positivity
  have hforcingAE : ∀ᵐ point ∂volume.restrict domain,
      forcing point = source point (vector point) - capillarity * (density point * graph 0 point) := by
    filter_upwards [Lp.coeFn_sub sourceClass (capillarity • weightedValue),
      Lp.coeFn_smul capillarity weightedValue,
      BoundedL2Superposition.lift_ae source hsource sourceBound hsourceNorm vector,
      BoundedL2Multiplier.scalar_ae density hdensity.aestronglyMeasurable densityBound hdensityAE (graph 0)]
      with point hsub hsmul hsourceAt hvalueAt
    change sourceClass point = source point (vector point) at hsourceAt
    change weightedValue point = density point * graph 0 point at hvalueAt
    simp only [forcing, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hsourceAt, hvalueAt]
  have hforcing : ∀ᵐ point ∂volume.restrict domain, |forcing point| ≤ forcingBound := by
    filter_upwards [hforcingAE, hdensityAE, hheight] with point hforcingAt hdensityAt hheightAt
    rw [hforcingAt]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul]
    have hdensityAbs : |density point| ≤ densityBound := by
      simpa only [Real.norm_eq_abs] using hdensityAt
    calc
      _ ≤ sourceBound + |capillarity| * (densityBound * heightBound) :=
        add_le_add (hsourceNorm point (vector point))
          (mul_le_mul_of_nonneg_left
            (mul_le_mul hdensityAbs hheightAt (abs_nonneg _) hdensityBound) (abs_nonneg _))
      _ = forcingBound := by dsimp only [forcingBound]; ring
  have hsourceAE : sourceClass =ᵐ[volume.restrict domain] fun point => source point (vector point) :=
    BoundedL2Superposition.lift_ae source hsource sourceBound hsourceNorm vector
  have hvalueAE : weightedValue =ᵐ[volume.restrict domain] fun point => density point * graph 0 point :=
    BoundedL2Multiplier.scalar_ae density hdensity.aestronglyMeasurable densityBound hdensityAE (graph 0)
  have hcompleted (test : SpatialPoint → ℝ) (htest : IsTestFn domain test) :
      (∫ point in domain, inner ℝ (flux point (vector point)) (gradient test point)) =
        ∫ point in domain, forcing point * test point := by
    have hsourcePair : inner ℝ sourceClass htest.testCls =
        ∫ point in domain, source point (vector point) * test point := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hsourceAE, htest.coeFn_testCls] with point hsourceAt htestAt
      rw [Real.inner_apply, hsourceAt, htestAt]
    have hvaluePair : inner ℝ weightedValue htest.testCls =
        ∫ point in domain, density point * graph 0 point * test point := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hvalueAE, htest.coeFn_testCls] with point hvalueAt htestAt
      rw [Real.inner_apply, hvalueAt, htestAt]
    have hforcingPair : inner ℝ forcing htest.testCls = ∫ point in domain, forcing point * test point := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [htest.coeFn_testCls] with point htestAt
      rw [Real.inner_apply, htestAt]
    rw [← hforcingPair]
    change _ = inner ℝ (sourceClass - capillarity • weightedValue) htest.testCls
    rw [inner_sub_left, real_inner_smul_left, hsourcePair, hvaluePair]
    have hactual := hequation test htest
    have hleft : (∫ point in domain, inner ℝ (flux point (vector point)) (gradient test point)) =
        ∫ point in domain, inner ℝ
          (metricViscousProfileFlux scale hscale frame density prescribed 0 point (vector point))
          (gradient test point) := by
      apply integral_congr_ae
      filter_upwards [hfluxAE] with point hpoint
      exact congrArg (fun value : SpatialPoint => inner ℝ value (gradient test point)) hpoint
    rw [hleft]
    linarith only [hactual]
  exact exists_C1_representative_of_local_nonlinear_weak_equation center radius hradius flux hflux.measurable
    (fun point _ => metricProfileEllipticExtension_zero scale hscale frame density prescribed slopeBound point)
    ellipticity vectorLip spatialLip hellipticity hvectorLip hspatialLip hmonotone hlipschitz hspatial
    graph hgraph forcing forcingBound hforcingBound hforcing hcompleted

end

end JSPPenrose.CoupledWarp
