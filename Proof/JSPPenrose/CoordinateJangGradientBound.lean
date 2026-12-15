module

public import JSPPenrose.MeasurableCoordinateJangFlux
public import JSPPenrose.CoordinateJangGradientSix
public import JSPPenrose.TranslatedUniformValueBound
public import JSPPenrose.InteriorDifferenceLimit

/-!
The genuine viscous coordinate Jang equation with bounded scalar
forcing has locally bounded weak gradient. All translated equations
come from that same graph and the actual smooth metric coefficients.
-/

@[expose] public section

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity NonlinearEvans

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem jang_gradient_locally_bounded
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (center : SpatialPoint) (radius innerRadius : ℝ)
    (hinnerRadius : 0 < innerRadius) (hradii : innerRadius < radius)
    (htarget : closedBall center radius ⊆ chart.chart.target)
    (viscosity : ℝ) (hviscosity : 0 < viscosity)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (forcing : L2D (ball center radius))
    (forcingBound : ℝ) (hforcingBound : 0 ≤ forcingBound)
    (hforcing : ∀ᵐ point ∂volume.restrict (ball center radius), |forcing point| ≤ forcingBound)
    (hequation : ∀ test : SpatialPoint → ℝ, IsTestFn (ball center radius) test →
      (∫ point in ball center radius, inner ℝ (chart.jangCoordinateFlux data viscosity point
        (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) =
        ∫ point in ball center radius, forcing point * test point) :
    ∃ bound > (0 : ℝ), ∀ index : Fin 3,
      ∀ᵐ point ∂volume.restrict (ball center innerRadius), |graph index.succ point| ≤ bound := by
  classical
  let domain := ball center radius
  let middleRadius := (innerRadius + radius) / 2
  let outerRadius := (innerRadius + middleRadius) / 2
  let controlled := closedBall center middleRadius
  have hinnerMiddle : innerRadius < middleRadius := by dsimp only [middleRadius]; linarith
  have hmiddleRadius : middleRadius < radius := by dsimp only [middleRadius]; linarith
  have hinnerOuter : innerRadius < outerRadius := by dsimp only [outerRadius]; linarith
  have houterMiddle : outerRadius < middleRadius := by dsimp only [outerRadius]; linarith
  have hcontrolledDomain : controlled ⊆ domain := closedBall_subset_ball hmiddleRadius
  obtain ⟨cutoff, hcutoff, hone, _⟩ := exists_isTestFn_one_nhdsSet_of_isCompact
    (isCompact_closedBall center middleRadius) isOpen_ball hcontrolledDomain
  obtain ⟨margin, hmargin, hmarginProperty⟩ := exists_margin_of_isCompact_subset_isOpen
    (isCompact_closedBall center outerRadius) isOpen_ball
    (closedBall_subset_ball houterMiddle)
  have hshiftControlled : ∀ direction step, |step| < margin → ∀ point ∈ ball center outerRadius,
      point + hshift direction step ∈ controlled := by
    intro direction step hsmall point hpoint
    exact ball_subset_closedBall (hmarginProperty direction step hsmall point (ball_subset_closedBall hpoint))
  obtain ⟨actualFlux, hactualMeasurable, hagree, ellipticity, hellipticity,
    coefficientBound, hcoefficientBound, hellipticityBound, spatialBound, hspatialBound,
    hmonotone, hlipschitz, hspatial⟩ :=
    chart.exists_measurable_jang_flux_bounds data center radius
      (hinnerRadius.trans hradii) htarget viscosity hviscosity
  obtain ⟨components, hcomponents⟩ := chart.exists_coordinate_viscous_flux data center radius
    (hinnerRadius.trans hradii) htarget viscosity graph
  let originalFlux := vectorOfClasses components
  have horiginalFlux : originalFlux =ᵐ[volume.restrict domain] fun point =>
      actualFlux point (vectorOfClasses (fun index => graph index.succ) point) := by
    filter_upwards [hcomponents, ae_restrict_mem isOpen_ball.measurableSet]
      with point hpoint hmem
    rw [hpoint, hagree point (ball_subset_closedBall hmem)]
  obtain ⟨source, hsource, hsourceBound, hsourceAE⟩ := bounded_source_representative
    (Lp.stronglyMeasurable forcing).measurable hforcingBound hforcing
  have hweak : ∀ test : SpatialPoint → ℝ, IsTestFn domain test →
      (∫ point in domain, inner ℝ (originalFlux point) (gradient test point)) =
        ∫ point in domain, source point * test point := by
    intro test htest
    calc
      _ = ∫ point in domain, inner ℝ (chart.jangCoordinateFlux data viscosity point
          (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [hcomponents] with point hpoint
        rw [hpoint]
      _ = ∫ point in domain, forcing point * test point := hequation test htest
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hsourceAE] with point hpoint
        rw [hpoint]
  have hgradientSixRegion := chart.jang_gradient_memLp_six data center radius outerRadius
    (hinnerRadius.trans hinnerOuter) (houterMiddle.trans hmiddleRadius) htarget viscosity
    hviscosity graph hgraph forcing hequation
  let working := ball center outerRadius
  have hworkingDomain : working ⊆ domain := ball_subset_ball (houterMiddle.trans hmiddleRadius).le
  have hworkingControlled : working ⊆ controlled :=
    (ball_subset_ball houterMiddle.le).trans ball_subset_closedBall
  have hshiftDomain : ∀ direction step, |step| < margin → ∀ point ∈ working,
      point + hshift direction step ∈ domain :=
    fun direction step hsmall point hpoint => hcontrolledDomain
      (hshiftControlled direction step hsmall point hpoint)
  have hmonotoneShift : ∀ direction step, |step| < margin → ∀ point ∈ working, ∀ first second,
      ellipticity * ‖first - second‖ ^ 2 ≤ inner ℝ
        (actualFlux (point + hshift direction step) first -
          actualFlux (point + hshift direction step) second) (first - second) :=
    fun direction step hsmall point hpoint => hmonotone _
      (ball_subset_closedBall (hshiftDomain direction step hsmall point hpoint))
  have hlipschitzShift : ∀ direction step, |step| < margin → ∀ point ∈ working, ∀ first second,
      ‖actualFlux (point + hshift direction step) first -
          actualFlux (point + hshift direction step) second‖ ≤ coefficientBound * ‖first - second‖ :=
    fun direction step hsmall point hpoint => hlipschitz _
      (ball_subset_closedBall (hshiftDomain direction step hsmall point hpoint))
  have hspatialShift : ∀ direction step, |step| < margin → ∀ point ∈ working,
      ‖actualFlux (point + hshift direction step) (vectorOfClasses (fun index => graph index.succ) point) -
        actualFlux point (vectorOfClasses (fun index => graph index.succ) point)‖ ≤
          spatialBound * |step| * ‖vectorOfClasses (fun index => graph index.succ) point‖ := by
    intro direction step hsmall point hpoint
    have h := hspatial (point + hshift direction step)
      (ball_subset_closedBall (hshiftDomain direction step hsmall point hpoint)) point
      (ball_subset_closedBall (hworkingDomain hpoint))
      (vectorOfClasses (fun index => graph index.succ) point)
    simpa only [add_sub_cancel_left, hshift, norm_smul, Real.norm_eq_abs,
      EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one] using h
  obtain ⟨bound, hbound, hquotient⟩ := exists_uniform_interior_difference_bound
    isOpen_ball isOpen_ball hworkingDomain hworkingControlled graph hgraph hcutoff hone
    actualFlux hactualMeasurable originalFlux horiginalFlux source hsource forcingBound hforcingBound
    hsourceBound hweak ellipticity coefficientBound spatialBound hellipticity hcoefficientBound
    hellipticityBound hspatialBound margin hmargin hshiftDomain hshiftControlled hmonotoneShift
    hlipschitzShift hspatialShift hgradientSixRegion center innerRadius outerRadius
    hinnerRadius.le hinnerOuter Subset.rfl
  refine ⟨bound, hbound, fun direction => ?_⟩
  have hinnerWorking : ball center innerRadius ⊆ working := ball_subset_ball hinnerOuter.le
  apply ae_gradient_bound_of_interior_differences isOpen_ball isOpen_ball.measurableSet
    (hinnerWorking.trans hworkingDomain) (hinnerWorking.trans hworkingControlled)
    graph hgraph hcutoff hone direction margin bound hmargin
    (fun step hsmall point hpoint => hshiftDomain direction step hsmall point (hinnerWorking hpoint))
    (fun step hsmall point hpoint => hshiftControlled direction step hsmall point (hinnerWorking hpoint))
  intro step hstep hsmall
  have hsmallBound := hquotient direction step hstep hsmall
  have hinnerDifference : interiorDifferenceGraph (region := domain) (inner := ball center innerRadius)
      isOpen_ball.measurableSet isOpen_ball.measurableSet direction step graph 0
        =ᵐ[volume.restrict (ball center innerRadius)]
      fun point => (graph 0 (point + hshift direction step) - graph 0 point) / step :=
    interiorDifferenceComponent_ae isOpen_ball.measurableSet isOpen_ball.measurableSet
      (hinnerWorking.trans hworkingDomain) direction step
      (fun point hpoint => hshiftDomain direction step hsmall point (hinnerWorking hpoint)) (graph 0)
  have hworkingDifference : interiorDifferenceGraph (region := domain) (inner := working)
      isOpen_ball.measurableSet isOpen_ball.measurableSet direction step graph 0
        =ᵐ[volume.restrict (ball center innerRadius)]
      fun point => (graph 0 (point + hshift direction step) - graph 0 point) / step :=
    ae_restrict_of_ae_restrict_of_subset hinnerWorking
      (interiorDifferenceComponent_ae isOpen_ball.measurableSet isOpen_ball.measurableSet
        hworkingDomain direction step (hshiftDomain direction step hsmall) (graph 0))
  filter_upwards [hsmallBound, hinnerDifference, hworkingDifference] with point hboundPoint hfirst hsecond
  rw [hfirst]
  rw [hsecond] at hboundPoint
  exact hboundPoint

end

end JSPPenrose.SmoothCoordinateChart
