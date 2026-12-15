module

public import JSPPenrose.NonlinearFluxDifference

/-!
The actual coordinate Jang flux satisfies the nonlinear Evans energy
estimate on a compact coordinate ball for every fixed positive viscosity.
The coefficient constants depend only on the chart and viscosity.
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

theorem exists_jangCoordinateFlux_evans_bound
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall center radius ⊆ chart.chart.target)
    (viscosity : ℝ) (hviscosity : 0 < viscosity) :
    ∃ ellipticity > (0 : ℝ), ∃ lipschitz ≥ (0 : ℝ), ∃ commutator ≥ (0 : ℝ),
      ∀ (region : Set SpatialPoint) (hregion : MeasurableSet region)
        (cutoff outerCutoff : SpatialPoint → ℝ)
        (hcutoff : IsTestFn region cutoff) (houter : IsTestFn region outerCutoff)
        (direction : Fin 3) (step : ℝ) (hstep : step ≠ 0)
        (hadmissible : ShiftAdmissible region cutoff outerCutoff direction step)
        (function : H01 region) (fluxComponents : Fin 3 → L2D region) (forcing : L2D region)
        (gradientBound : ℝ) (hgradientBound : 0 ≤ gradientBound),
      (∀ point, ‖gradient cutoff point‖ ≤ gradientBound) →
      (∀ point ∈ tsupport cutoff, point ∈ closedBall center radius ∧
        point + hshift direction step ∈ closedBall center radius) →
      (∀ᵐ point ∂volume.restrict region,
        vectorOfClasses fluxComponents point = chart.jangCoordinateFlux data viscosity point
          (vectorOfClasses (fun index => (function : H1amb region) index.succ) point)) →
      ((∑ index : Fin 3, inner ℝ (fluxComponents index)
        ((evansTest hregion hcutoff houter hadmissible function : H1amb region) index.succ)) =
        inner ℝ forcing ((evansTest hregion hcutoff houter hadmissible function : H1amb region) 0)) →
      ellipticity / 4 * (∑ index : Fin 3, ‖mulTest hcutoff
        (diffQuotD direction step hregion ((function : H1amb region) index.succ))‖ ^ 2) ≤
        (hcutoff.supNorm ^ 2 / ellipticity + 1) * ‖forcing‖ ^ 2 +
        (commutator ^ 2 / ellipticity + commutator) * hcutoff.supNorm ^ 2 *
          (∑ index : Fin 3, ‖(function : H1amb region) index.succ‖ ^ 2) +
        ((4 * lipschitz ^ 2 / ellipticity + commutator) * gradientBound ^ 2 +
          (isTestFn_mul hcutoff hcutoff).partialSupNorm direction ^ 2) *
            ‖(function : H1amb region) direction.succ‖ ^ 2 := by
  obtain ⟨metricEllipticity, hmetricEllipticity, densityLower, hdensityLower,
    commutator, hcommutator, hmonotone, hspatial⟩ :=
    chart.exists_jangCoordinateFlux_bounds data center radius hradius htarget viscosity hviscosity.le
  obtain ⟨lipschitz, hlipschitz, hlip⟩ :=
    chart.exists_jangCoordinateFlux_vector_lipschitz data center radius hradius htarget viscosity
  let ellipticity := densityLower * viscosity * metricEllipticity
  have hellipticity : 0 < ellipticity := by dsimp only [ellipticity]; positivity
  refine ⟨ellipticity, hellipticity, lipschitz, hlipschitz, commutator, hcommutator, ?_⟩
  intro region hregion cutoff outerCutoff hcutoff houter direction step hstep hadmissible
    function fluxComponents forcing gradientBound hgradientBound hgradient hcontrolled hflux hweak
  let components (index : Fin 3) := (function : H1amb region) index.succ
  have hsquareSupport : tsupport (fun point => cutoff point * cutoff point) = tsupport cutoff := by
    apply congrArg closure
    ext point
    change (cutoff point * cutoff point ≠ 0) ↔ cutoff point ≠ 0
    simp
  have hcontrolled' : ∀ point ∈ tsupport cutoff, point ∈ closedBall center radius ∧
      point + hshift direction step ∈ closedBall center radius ∧
      point + hshift direction step ∈ region := by
    intro point hpoint
    exact ⟨(hcontrolled point hpoint).1, (hcontrolled point hpoint).2,
      hadmissible.shift_in point (by
        rwa [hsquareSupport])⟩
  have htranslated := translated_flux_bounds hregion hcutoff direction step hstep components
    fluxComponents (chart.jangCoordinateFlux data viscosity) ellipticity lipschitz commutator
    hellipticity hlipschitz hcommutator hflux hcontrolled' hmonotone hlip hspatial
  let originalNorm : SpatialPoint → ℝ := fun point => ‖vectorOfClasses components point‖
  have hnormMem : MemLp originalNorm 2 (volume.restrict region) :=
    (Lp.memLp (vectorOfClasses components)).norm
  let originalGradient := hnormMem.toLp originalNorm
  have hcoefficients : ∀ᵐ point ∂volume.restrict region, cutoff point ≠ 0 →
      let differenceGradient := vectorOfClasses (fun index =>
        diffQuotD direction step hregion ((function : H1amb region) index.succ)) point
      let differenceFlux := vectorOfClasses (fun index =>
        diffQuotD direction step hregion (fluxComponents index)) point
      0 ≤ originalGradient point ∧
      ellipticity * ‖differenceGradient‖ ^ 2 ≤ inner ℝ differenceFlux differenceGradient +
        commutator * originalGradient point * ‖differenceGradient‖ ∧
      ‖differenceFlux‖ ≤ lipschitz * ‖differenceGradient‖ + commutator * originalGradient point := by
    filter_upwards [htranslated, hnormMem.coeFn_toLp] with point hbound hnorm hnonzero
    rw [hnorm]
    exact ⟨norm_nonneg _, hbound hnonzero⟩
  have henergy := discrete_energy_bound hregion hcutoff houter hadmissible function fluxComponents
    forcing originalGradient ellipticity lipschitz commutator gradientBound hellipticity hlipschitz
    hcommutator hgradientBound hgradient hweak hcoefficients
  have hnorm : ‖originalGradient‖ ^ 2 = ∑ index : Fin 3, ‖components index‖ ^ 2 := by
    have hvectorNorm : ‖originalGradient‖ ^ 2 = ‖vectorOfClasses components‖ ^ 2 := by
      rw [L2.norm_sq_eq_integral_sq, ← real_inner_self_eq_norm_sq (vectorOfClasses components), L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hnormMem.coeFn_toLp] with point hpoint
      change originalGradient point = originalNorm point at hpoint
      rw [hpoint, real_inner_self_eq_norm_sq]
    rw [hvectorNorm, ← (EllipticPdes.H1Graph.lpPiLpEquiv (volume.restrict region)).norm_map]
    simp only [vectorOfClasses, LinearIsometryEquiv.apply_symm_apply, PiLp.norm_sq_eq_of_L2]
  simpa only [hnorm, components] using henergy

end

end JSPPenrose.SmoothCoordinateChart
