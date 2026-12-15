module

public import JSPPenrose.CoordinateJangGradientBound
public import JSPPenrose.TranslatedGradientHolder

/-!
The actual positive-viscosity Jang equation has a Holder continuous
representative for each weak coordinate derivative. All coefficients,
translated equations and source bounds come from the same weak graph.
-/

@[expose] public section

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity NonlinearEvans

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem jang_gradient_locally_holder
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
    ∀ point ∈ ball center innerRadius, ∃ localRadius > 0,
      ∀ direction : Fin 3, ∃ representative : SpatialPoint → ℝ,
        ContinuousOn representative (ball point localRadius) ∧
        (representative =ᵐ[volume.restrict (ball point localRadius)] graph direction.succ) ∧
        ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
          ∀ x ∈ ball point localRadius, ∀ y ∈ ball point localRadius,
            |representative y - representative x| ≤ constant * dist y x ^ exponent := by
  classical
  let domain := ball center radius
  let middleRadius := (innerRadius + radius) / 2
  let outerRadius := (5 * innerRadius + radius) / 6
  let controlled := closedBall center middleRadius
  have hinnerMiddle : innerRadius < middleRadius := by dsimp only [middleRadius]; linarith
  have hmiddleRadius : middleRadius < radius := by dsimp only [middleRadius]; linarith
  have hinnerOuter : innerRadius < outerRadius := by dsimp only [outerRadius]; linarith
  have houterMiddle : outerRadius < middleRadius := by dsimp only [outerRadius,middleRadius]; linarith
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
  let localRadius := (outerRadius - innerRadius) / 2
  have hlocalRadius : 0 < localRadius := by dsimp only [localRadius]; linarith
  have hlocalSubset (point : SpatialPoint) (hpoint : point ∈ ball center innerRadius) :
      ball point localRadius ⊆ working := by
    apply ball_subset_ball'
    have hdist : dist point center < innerRadius := hpoint
    dsimp only [localRadius]
    linarith
  have hlocalHolder (direction : Fin 3) (point : SpatialPoint) (hpoint : point ∈ ball center innerRadius) :
      ∃ representative : SpatialPoint → ℝ,
        ContinuousOn representative (ball point (localRadius / 4)) ∧
        (representative =ᵐ[volume.restrict (ball point (localRadius / 4))] graph direction.succ) ∧
        ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
          ∀ x ∈ ball point (localRadius / 4), ∀ y ∈ ball point (localRadius / 4),
            |representative y - representative x| ≤ constant * dist y x ^ exponent := by
    exact gradient_holder_of_measurable_flux_bounds isOpen_ball point localRadius hlocalRadius
      ((hlocalSubset point hpoint).trans hworkingDomain)
      ((hlocalSubset point hpoint).trans hworkingControlled) graph hgraph hcutoff hone
      actualFlux hactualMeasurable originalFlux horiginalFlux source hsource forcingBound hforcingBound
      hsourceBound hweak ellipticity coefficientBound spatialBound hellipticity hcoefficientBound
      hellipticityBound hspatialBound margin hmargin
      (fun direction step hsmall other hother => hshiftDomain direction step hsmall other
        (hlocalSubset point hpoint hother))
      (fun direction step hsmall other hother => hshiftControlled direction step hsmall other
        (hlocalSubset point hpoint hother))
      (fun direction step hsmall other hother => hmonotoneShift direction step hsmall other
        (hlocalSubset point hpoint hother))
      (fun direction step hsmall other hother => hlipschitzShift direction step hsmall other
        (hlocalSubset point hpoint hother))
      (fun direction step hsmall other hother => hspatialShift direction step hsmall other
        (hlocalSubset point hpoint hother))
      (hgradientSixRegion.mono_measure (Measure.restrict_mono (hlocalSubset point hpoint) le_rfl)) direction
  intro point hpoint
  exact ⟨localRadius / 4, div_pos hlocalRadius (by norm_num),
    fun direction => hlocalHolder direction point hpoint⟩

end

end JSPPenrose.SmoothCoordinateChart
