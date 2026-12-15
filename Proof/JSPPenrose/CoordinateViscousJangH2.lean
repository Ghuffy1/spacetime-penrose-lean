module

public import JSPPenrose.CoordinateViscousFluxClass
public import JSPPenrose.CoordinateNonlinearEvans
public import JSPPenrose.NonlinearEvansWeakLimit
public import EllipticPdes.Regularity.Local.InteriorH2

/-!
Interior second weak derivatives for the genuine coordinate viscous
Jang equation. The proof uses the nonlinear monotonicity estimate on
an H01 localization of the original W12 graph.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity NonlinearEvans

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_interior_jang_second_weak_derivatives
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall center radius ⊆ chart.chart.target)
    (viscosity : ℝ) (hviscosity : 0 < viscosity)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (forcing : L2D (ball center radius))
    (hequation : ∀ test : SpatialPoint → ℝ, IsTestFn (ball center radius) test →
      (∫ point in ball center radius, inner ℝ (chart.jangCoordinateFlux data viscosity point
        (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) =
        ∫ point in ball center radius, forcing point * test point)
    {compact : Set SpatialPoint} (hcompact : IsCompact compact) (hinside : compact ⊆ ball center radius) :
    ∀ direction index : Fin 3, ∃ derivative : L2D compact,
      HasWeakDerivOn compact direction
        (restrictL2 (Ω := compact) (extendL2 isOpen_ball.measurableSet (graph index.succ))) derivative := by
  classical
  let region := ball center radius
  have hregion : IsOpen region := isOpen_ball
  let tower := cutoffTowerOfIsCompactSubsetIsOpen hcompact hregion hinside
  obtain ⟨localization, hlocalization, hlocalizationOne, _⟩ :=
    exists_isTestFn_one_nhdsSet_of_isCompact tower.hθ.hasCompactSupport hregion tower.hθ.tsupport_subset
  let localized : H01 region :=
    ⟨cutoffMul hlocalization graph, cutoffMul_mem_H01_of_mem_W12 hregion hlocalization hgraph⟩
  obtain ⟨originalFlux, horiginalFlux⟩ := chart.exists_coordinate_viscous_flux data
    center radius hradius htarget viscosity graph
  obtain ⟨localizedFlux, hlocalizedFlux⟩ := chart.exists_coordinate_viscous_flux data
    center radius hradius htarget viscosity (localized : H1amb region)
  have hweak := chart.coordinate_flux_weak_form data viscosity graph forcing originalFlux
    horiginalFlux hequation
  obtain ⟨ellipticity, hellipticity, lipschitz, hlipschitz, commutator, hcommutator, henergy⟩ :=
    chart.exists_jangCoordinateFlux_evans_bound data center radius hradius htarget viscosity hviscosity
  have hgradientContinuous : Continuous (gradient tower.ξ) := by
    change Continuous (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm
      (fderiv ℝ tower.ξ point))
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp
      (tower.hξ.contDiff.continuous_fderiv (by simp))
  have hgradientCompact : HasCompactSupport (gradient tower.ξ) :=
    (tower.hξ.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left
      (g := (InnerProductSpace.toDual ℝ SpatialPoint).symm) (map_zero _)
  obtain ⟨rawGradientBound, hrawGradientBound⟩ :=
    hgradientCompact.exists_bound_of_continuous hgradientContinuous
  let gradientBound := max rawGradientBound 0
  have hgradientBound : 0 ≤ gradientBound := le_max_right _ _
  have hgradient (point : SpatialPoint) : ‖gradient tower.ξ point‖ ≤ gradientBound :=
    (hrawGradientBound point).trans (le_max_left _ _)
  obtain ⟨margin, hmargin, hmarginTower, hadmissible⟩ := tower.exists_shiftAdmissible
  have hVtheta : compact ⊆ tsupport tower.θ := by
    intro point hpoint
    apply tower.tsupport_xi_subset
    apply tower.tsupport_zeta_subset
    apply subset_tsupport tower.ζ
    rw [Function.mem_support, tower.zeta_eqOn_one hpoint]
    exact one_ne_zero
  have hlocalizationCompact : ∀ᶠ point in 𝓝ˢ compact, localization point = 1 :=
    hlocalizationOne.filter_mono (nhdsSet_mono hVtheta)
  intro direction index
  let energyBound := (4 / ellipticity) *
    ((tower.hξ.supNorm ^ 2 / ellipticity + 1) * ‖forcing‖ ^ 2 +
      (commutator ^ 2 / ellipticity + commutator) * tower.hξ.supNorm ^ 2 *
        (∑ derivative : SpatialIndex, ‖(localized : H1amb region) derivative.succ‖ ^ 2) +
      ((4 * lipschitz ^ 2 / ellipticity + commutator) * gradientBound ^ 2 +
        (isTestFn_mul tower.hξ tower.hξ).partialSupNorm index ^ 2) *
          ‖(localized : H1amb region) index.succ‖ ^ 2)
  have hquotientEnergy (step : ℝ) (hstep : step ≠ 0) (hsmall : |step| < margin) :
      (∑ derivative : SpatialIndex, ‖mulTest tower.hξ
        (diffQuotD index step hregion.measurableSet ((localized : H1amb region) derivative.succ))‖ ^ 2) ≤
        energyBound := by
    have htest := hadmissible index step hsmall
    have hlocalizedEquation := localized_evans_equation hregion tower.hξ tower.hθ hlocalization
      hlocalizationOne htest graph hgraph originalFlux localizedFlux forcing
      (chart.jangCoordinateFlux data viscosity) horiginalFlux hlocalizedFlux hweak
    have hcontrolled : ∀ point ∈ tsupport tower.ξ, point ∈ closedBall center radius ∧
        point + hshift index step ∈ closedBall center radius := by
      intro point hpoint
      exact ⟨ball_subset_closedBall (tower.hξ.tsupport_subset hpoint),
        ball_subset_closedBall (tower.hmargin index step (hsmall.trans_le hmarginTower)
          point (tower.tsupport_xi_subset hpoint))⟩
    have hbound := henergy region hregion.measurableSet tower.ξ tower.θ tower.hξ tower.hθ
      index step hstep htest localized localizedFlux forcing gradientBound hgradientBound
      hgradient hcontrolled hlocalizedFlux hlocalizedEquation
    dsimp only [energyBound]
    rw [div_mul_eq_mul_div, le_div_iff₀ hellipticity]
    linarith
  have hshiftInside (step : ℝ) (hsmall : |step| < margin) :
      ∀ point ∈ tsupport tower.ξ, point + hshift index step ∈ region := by
    intro point hpoint
    exact tower.hmargin index step (hsmall.trans_le hmarginTower)
      point (tower.tsupport_xi_subset hpoint)
  obtain ⟨secondGraph, hsecondGraph, hsecondValue, hsecondWeak⟩ :=
    exists_cutoff_weak_derivative hregion.measurableSet tower.hξ localized index margin hmargin energyBound
      hshiftInside hquotientEnergy
  refine ⟨restrictL2 (Ω := compact) (extendL2 hregion.measurableSet (secondGraph direction.succ)), ?_⟩
  have hrestricted := hasWeakDerivOn_of_hasWeakDeriv (V := compact) direction (hsecondWeak direction)
  have hremoveInner := restrictL2_extendL2_mulTest_of_eqOn hregion.measurableSet
    hcompact.isClosed.measurableSet hinside tower.hξ tower.xi_eqOn_one_base
    ((localized : H1amb region) index.succ)
  have hremoveOuter := restrictL2_extendL2_cutoffMul hregion.measurableSet
    hcompact.isClosed.measurableSet hinside hlocalization hlocalizationCompact graph index.succ
  rw [hremoveInner] at hrestricted
  change HasWeakDerivOn compact direction
    (restrictL2 (Ω := compact) (extendL2 hregion.measurableSet
      (cutoffMul hlocalization graph index.succ))) _ at hrestricted
  rw [hremoveOuter] at hrestricted
  exact hrestricted

end

end JSPPenrose.SmoothCoordinateChart
