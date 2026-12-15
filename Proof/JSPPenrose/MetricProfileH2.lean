module

public import JSPPenrose.MetricViscousFluxBounds
public import JSPPenrose.NonlinearFluxH2
public import JSPPenrose.BoundedL2Multiplier
public import JSPPenrose.BoundedL2Superposition
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The original profile weak equation supplies the nonlinear H² estimate. -/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Topology
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NonlinearEvans

theorem exists_metric_profile_second_weak_derivatives
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint) (hframe : Continuous frame)
    (density prescribed : SpatialPoint → ℝ) (hdensity : Continuous density)
    (hprescribed : Continuous prescribed)
    (hframeC1 : ContDiffOn ℝ 1 frame (closedBall center radius))
    (hdensityC1 : ContDiffOn ℝ 1 density (closedBall center radius))
    (hprescribedC1 : ContDiffOn ℝ 1 prescribed (closedBall center radius))
    (densityLower matrixLower : ℝ) (hdensityLower : 0 < densityLower) (hmatrixLower : 0 < matrixLower)
    (hdensityPositive : ∀ point ∈ closedBall center radius, densityLower ≤ density point)
    (hframeCoercive : ∀ point ∈ closedBall center radius, ∀ vector : SpatialPoint,
      matrixLower * ‖vector‖ ^ 2 ≤ ‖frame point vector‖ ^ 2)
    (scale : ℝ) (hscale : 0 < scale)
    (viscosity capillarity : ℝ) (hviscosity : 0 < viscosity)
    (source : SpatialPoint → SpatialPoint → ℝ)
    (hsource : Continuous (fun pair : SpatialPoint × SpatialPoint => source pair.1 pair.2))
    (sourceBound : ℝ) (hsourceBound : ∀ point vector, |source point vector| ≤ sourceBound)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (hequation : ∀ test : H01 (ball center radius),
      (∫ point in ball center radius, inner ℝ
        (metricViscousProfileFlux scale hscale frame density prescribed viscosity point
          (vectorOfClasses (fun index => graph index.succ) point))
        (vectorOfClasses (fun index => (test : H1amb (ball center radius)) index.succ) point)) +
      capillarity * (∫ point in ball center radius,
        density point * graph 0 point * (test : H1amb (ball center radius)) 0 point) =
      ∫ point in ball center radius,
        source point (vectorOfClasses (fun index => graph index.succ) point) *
          (test : H1amb (ball center radius)) 0 point)
    {compact : Set SpatialPoint} (hcompact : IsCompact compact) (hinside : compact ⊆ ball center radius) :
    ∀ direction index : SpatialIndex, ∃ derivative : L2D compact,
      HasWeakDerivOn compact direction
        (restrictL2 (Ω := compact) (extendL2 isOpen_ball.measurableSet (graph index.succ))) derivative := by
  let domain := ball center radius
  let controlled := closedBall center radius
  let flux := metricViscousProfileFlux scale hscale frame density prescribed viscosity
  letI : IsFiniteMeasure (volume.restrict domain) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall center radius).measure_lt_top⟩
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
  have hdensityNorm (point : SpatialPoint) (hpoint : point ∈ controlled) : |density point| ≤ densityBound :=
    (hrawDensityBound point hpoint).trans (le_max_left _ _)
  obtain ⟨frameLip, hframeLip⟩ := hframeC1.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall center radius) (isCompact_closedBall center radius)
  obtain ⟨densityLip, hdensityLip⟩ := hdensityC1.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall center radius) (isCompact_closedBall center radius)
  obtain ⟨prescribedLip, hprescribedLip⟩ := hprescribedC1.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall center radius) (isCompact_closedBall center radius)
  let ellipticity := densityLower * viscosity * matrixLower
  let vectorLip := densityBound * (Real.exp 1 + |viscosity|) * frameBound ^ 2
  let spatialLip := densityBound * (2 * (Real.exp 1 + |viscosity|) * frameBound * frameLip +
    scale * Real.exp 1 * prescribedLip * frameBound ^ 2) +
      densityLip * (Real.exp 1 + |viscosity|) * frameBound ^ 2
  have hellipticity : 0 < ellipticity := mul_pos (mul_pos hdensityLower hviscosity) hmatrixLower
  have hvectorLip : 0 ≤ vectorLip := by dsimp only [vectorLip]; positivity
  have hspatialLip : 0 ≤ spatialLip := by dsimp only [spatialLip]; positivity
  have hmonotone (point : SpatialPoint) (hpoint : point ∈ controlled) (first second : SpatialPoint) :
      ellipticity * ‖first - second‖ ^ 2 ≤ inner ℝ (flux point first - flux point second) (first - second) :=
    metricViscousProfileFlux_strongly_monotone scale hscale frame density prescribed
      viscosity densityLower matrixLower hviscosity.le hdensityLower.le point
      (hdensityPositive point hpoint) (hframeCoercive point hpoint) first second
  have hlip (point : SpatialPoint) (hpoint : point ∈ controlled) (first second : SpatialPoint) :
      ‖flux point first - flux point second‖ ≤ vectorLip * ‖first - second‖ :=
    metricViscousProfileFlux_lipschitz_bound scale hscale frame density prescribed viscosity
      frameBound densityBound hframeBound hdensityBound point
      (hframeNorm point hpoint) (hdensityNorm point hpoint) first second
  have hspatial (first : SpatialPoint) (hfirst : first ∈ controlled)
      (second : SpatialPoint) (hsecond : second ∈ controlled) (vector : SpatialPoint) :
      ‖flux first vector - flux second vector‖ ≤ spatialLip * ‖first - second‖ * ‖vector‖ := by
    exact metricViscousProfileFlux_spatial_bound scale hscale frame density prescribed viscosity
      frameBound densityBound frameLip densityLip prescribedLip hframeBound hdensityBound
      frameLip.coe_nonneg densityLip.coe_nonneg prescribedLip.coe_nonneg first second
      (hframeNorm first hfirst) (hframeNorm second hsecond) (hdensityNorm first hfirst)
      (by simpa only [dist_eq_norm] using hframeLip.dist_le_mul first hfirst second hsecond)
      (by simpa only [dist_eq_norm, Real.norm_eq_abs] using hdensityLip.dist_le_mul first hfirst second hsecond)
      (by simpa only [dist_eq_norm, Real.norm_eq_abs] using hprescribedLip.dist_le_mul first hfirst second hsecond)
      vector
  have hflux : Continuous (Function.uncurry flux) :=
    metricViscousProfileFlux_continuous scale hscale frame hframe density prescribed hdensity hprescribed viscosity
  have hfluxMeasurable (current : H1amb domain) : AEStronglyMeasurable
      (fun point => flux point (vectorOfClasses (fun index => current index.succ) point))
      (volume.restrict domain) :=
    hflux.comp_aestronglyMeasurable
      (continuous_id.aestronglyMeasurable.prodMk
        (Lp.aestronglyMeasurable (vectorOfClasses (fun index => current index.succ))))
  have hdensityAE : ∀ᵐ point ∂volume.restrict domain, ‖density point‖ ≤ densityBound := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hpoint
    exact hdensityNorm point (ball_subset_closedBall hpoint)
  let weightedValue := BoundedL2Multiplier.scalar density hdensity.aestronglyMeasurable densityBound hdensityAE (graph 0)
  let sourceClass := BoundedL2Superposition.lift source hsource sourceBound hsourceBound
    (vectorOfClasses (fun index => graph index.succ))
  let forcing : L2D domain := sourceClass - capillarity • weightedValue
  have hsourcePair (test : H01 domain) : inner ℝ sourceClass ((test : H1amb domain) 0) =
      ∫ point in domain, source point (vectorOfClasses (fun index => graph index.succ) point) *
        (test : H1amb domain) 0 point := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [BoundedL2Superposition.lift_ae source hsource sourceBound hsourceBound
      (vectorOfClasses (fun index => graph index.succ))] with point hpoint
    simp only [Real.inner_apply, sourceClass, hpoint]
  have hvaluePair (test : H01 domain) : inner ℝ weightedValue ((test : H1amb domain) 0) =
      ∫ point in domain, density point * graph 0 point * (test : H1amb domain) 0 point := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [BoundedL2Multiplier.scalar_ae density hdensity.aestronglyMeasurable
      densityBound hdensityAE (graph 0)] with point hpoint
    simp only [Real.inner_apply, weightedValue, hpoint]
  have hcompleted (test : H01 domain) :
      (∫ point in domain, inner ℝ (flux point (vectorOfClasses (fun index => graph index.succ) point))
        (vectorOfClasses (fun index => (test : H1amb domain) index.succ) point)) =
      inner ℝ forcing ((test : H1amb domain) 0) := by
    have horiginal := hequation test
    rw [← hsourcePair test, ← hvaluePair test] at horiginal
    change _ = inner ℝ (sourceClass - capillarity • weightedValue) ((test : H1amb domain) 0)
    rw [inner_sub_left, real_inner_smul_left]
    linarith only [horiginal]
  exact exists_second_weak_derivatives_of_nonlinear_flux center radius flux
    ellipticity vectorLip spatialLip hellipticity hvectorLip hspatialLip
    (fun point _ => metricViscousProfileFlux_zero scale hscale frame density prescribed viscosity point)
    hmonotone hlip hspatial hfluxMeasurable graph hgraph forcing hcompleted hcompact hinside

end

end JSPPenrose.CoupledWarp
