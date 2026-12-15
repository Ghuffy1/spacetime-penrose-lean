module

public import JSPPenrose.NonlinearLocalC1
public import JSPPenrose.CoupledSpatialCoefficient

/-!
A bounded weak solution of the actual metric profile equation has an
interior C1 representative. The spatial estimate uses the coordinate
matrix directly, and the forcing includes the actual capillary term.
-/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Topology MatrixOrder Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NonlinearEvans

theorem exists_metric_profile_C1_representative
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
    (viscosity capillarity : ℝ) (hviscosity : 0 < viscosity)
    (source : SpatialPoint → SpatialPoint → ℝ)
    (hsource : Continuous (fun pair : SpatialPoint × SpatialPoint => source pair.1 pair.2))
    (sourceBound heightBound : ℝ) (hsourceBound : 0 ≤ sourceBound) (hheightBound : 0 ≤ heightBound)
    (hsourceNorm : ∀ point vector, |source point vector| ≤ sourceBound)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (hheight : ∀ᵐ point ∂volume.restrict (ball center radius), |graph 0 point| ≤ heightBound)
    (hequation : ∀ test : SpatialPoint → ℝ, IsTestFn (ball center radius) test →
      (∫ point in ball center radius, inner ℝ
        (metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame (matrix other))
          density prescribed viscosity point (vectorOfClasses (fun index => graph index.succ) point))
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
  let flux := metricViscousProfileFlux scale hscale frame density prescribed viscosity
  let vector := vectorOfClasses (fun index => graph index.succ)
  letI : IsFiniteMeasure (volume.restrict domain) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono ball_subset_closedBall).trans_lt
      (isCompact_closedBall center radius).measure_lt_top⟩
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
  let ellipticity := densityLower * viscosity * matrixLower
  let vectorLip := densityBound * (Real.exp 1 + |viscosity|) * frameBound ^ 2
  have hellipticity : 0 < ellipticity := mul_pos (mul_pos hdensityLower hviscosity) hmatrixLower
  have hvectorLip : 0 ≤ vectorLip := by dsimp only [vectorLip]; positivity
  obtain ⟨spatialLip, hspatialLip, hspatialBound⟩ := exists_metric_viscous_spatial_bound
    matrix density prescribed controlled (isCompact_closedBall center radius) (convex_closedBall center radius)
    hmatrixC1 hdensityC1 hprescribedC1 hpositive matrixLower hmatrixLower hmatrixCoercive
    scale viscosity hscale hviscosity.le
  have hmonotone (point : SpatialPoint) (hpoint : point ∈ controlled) (first second : SpatialPoint) :
      ellipticity * ‖first - second‖ ^ 2 ≤ inner ℝ (flux point first - flux point second) (first - second) := by
    apply metricViscousProfileFlux_strongly_monotone scale hscale frame density prescribed
      viscosity densityLower matrixLower hviscosity.le hdensityLower.le point (hdensityPositive point hpoint)
    intro value
    change matrixLower * ‖value‖ ^ 2 ≤ ‖positiveMatrixFrame (matrix point) value‖ ^ 2
    rw [positiveMatrixFrame_norm_sq (matrix point) (hsemidefinite point)]
    exact hmatrixCoercive point hpoint value
  have hlipschitz (point : SpatialPoint) (hpoint : point ∈ controlled) (first second : SpatialPoint) :
      ‖flux point first - flux point second‖ ≤ vectorLip * ‖first - second‖ :=
    metricViscousProfileFlux_lipschitz_bound scale hscale frame density prescribed viscosity
      frameBound densityBound hframeBound hdensityBound point
      (hframeNorm point hpoint) (hdensityNorm point hpoint) first second
  have hspatial (first : SpatialPoint) (hfirst : first ∈ controlled)
      (second : SpatialPoint) (hsecond : second ∈ controlled) (value : SpatialPoint) :
      ‖flux first value - flux second value‖ ≤ spatialLip * ‖first - second‖ * ‖value‖ :=
    hspatialBound viscosity hviscosity.le le_rfl first hfirst second hsecond value
  have hflux : Continuous (Function.uncurry flux) :=
    metricViscousProfileFlux_continuous scale hscale frame hframe density prescribed hdensity hprescribed viscosity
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
    linarith only [hequation test htest]
  exact exists_C1_representative_of_local_nonlinear_weak_equation center radius hradius flux hflux.measurable
    (fun point _ => metricViscousProfileFlux_zero scale hscale frame density prescribed viscosity point)
    ellipticity vectorLip spatialLip hellipticity hvectorLip hspatialLip hmonotone hlipschitz hspatial
    graph hgraph forcing forcingBound hforcingBound hforcing hcompleted

theorem metric_profile_solution_interior_C1
    (domain : Set SpatialPoint) (hdomain : MeasurableSet domain)
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (hinside : ball center radius ⊆ domain)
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
    (viscosity capillarity : ℝ) (hviscosity : 0 < viscosity)
    (source : SpatialPoint → SpatialPoint → ℝ)
    (hsource : Continuous (fun pair : SpatialPoint × SpatialPoint => source pair.1 pair.2))
    (sourceBound heightBound : ℝ) (hsourceBound : 0 ≤ sourceBound) (hheightBound : 0 ≤ heightBound)
    (hsourceNorm : ∀ point vector, |source point vector| ≤ sourceBound)
    (function : EllipticPdes.H1Graph.H01 volume domain)
    (hheight : ∀ᵐ point ∂volume.restrict domain,
      |EllipticPdes.H1Graph.fnL function.val point| ≤ heightBound)
    (hequation : ∀ test : EllipticPdes.H1Graph.H01 volume domain,
      (∫ point in domain, inner ℝ
        (metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame (matrix other))
          density prescribed viscosity point (EllipticPdes.H1Graph.gradL function.val point))
        (EllipticPdes.H1Graph.gradL test.val point)) +
      capillarity * (∫ point in domain, density point * EllipticPdes.H1Graph.fnL function.val point *
        EllipticPdes.H1Graph.fnL test.val point) =
      ∫ point in domain, source point (EllipticPdes.H1Graph.gradL function.val point) *
        EllipticPdes.H1Graph.fnL test.val point) :
    ∃ representative : SpatialPoint → ℝ,
      ContDiffOn ℝ 1 representative (ball center (radius / 8)) ∧
      (representative =ᵐ[volume.restrict (ball center (radius / 8))]
        EllipticPdes.H1Graph.fnL function.val) ∧
      ∀ direction, ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
        ∀ x ∈ ball center (radius / 8), ∀ y ∈ ball center (radius / 8),
          |partialD direction representative y - partialD direction representative x| ≤
            constant * dist y x ^ exponent := by
  let whole := EllipticPdes.H1Graph.h1Equiv domain function.val
  let graph := localGraphRestriction hdomain (ball center radius) whole
  obtain ⟨hgraph, hlocalEquation⟩ := profile_equation_localizes domain hdomain center radius hinside
    (fun other => positiveMatrixFrame (matrix other)) density prescribed scale hscale
    viscosity capillarity source function hequation
  have hvalue : graph 0 =ᵐ[volume.restrict (ball center radius)]
      EllipticPdes.H1Graph.fnL function.val :=
    localGraphRestriction_ae hdomain isOpen_ball.measurableSet hinside whole 0
  have hlocalHeight : ∀ᵐ point ∂volume.restrict (ball center radius), |graph 0 point| ≤ heightBound := by
    filter_upwards [hvalue, ae_restrict_of_ae_restrict_of_subset hinside hheight] with point hvalueAt hheightAt
    rwa [hvalueAt]
  obtain ⟨representative, hC1, hrepresentative, _, hholder⟩ :=
    exists_metric_profile_C1_representative center radius hradius matrix hmatrix hsemidefinite
      density prescribed hdensity hprescribed hmatrixC1 hdensityC1 hprescribedC1 hpositive
      densityLower matrixLower hdensityLower hmatrixLower hdensityPositive hmatrixCoercive
      scale hscale viscosity capillarity hviscosity source hsource sourceBound heightBound
      hsourceBound hheightBound hsourceNorm graph hgraph hlocalHeight hlocalEquation
  have hsmall : ball center (radius / 8) ⊆ ball center radius := ball_subset_ball (by linarith)
  exact ⟨representative, hC1,
    hrepresentative.trans (ae_restrict_of_ae_restrict_of_subset hsmall hvalue), hholder⟩

end

end JSPPenrose.CoupledWarp
