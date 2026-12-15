module

public import JSPPenrose.NonlinearFluxDifference
public import JSPPenrose.NonlinearEvansLocalization
public import JSPPenrose.NonlinearEvansWeakLimit
public import EllipticPdes.Regularity.Local.InteriorH2

/-!
Interior second weak derivatives for a measurable nonlinear flux with
uniform strong monotonicity and Lipschitz bounds in its gradient and
spatial variables. The solution is an actual W12 graph with L2 forcing.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Classical ContDiff RealInnerProductSpace Topology
open EllipticPdes.Sobolev EllipticPdes.Regularity

private theorem nonlinear_discrete_energy
    (flux : SpatialPoint → SpatialPoint → SpatialPoint)
    (controlled : Set SpatialPoint) (ellipticity lipschitz commutator : ℝ)
    (hellipticity : 0 < ellipticity) (hlipschitz : 0 ≤ lipschitz) (hcommutator : 0 ≤ commutator)
    (hmonotone : ∀ point ∈ controlled, ∀ first second,
      ellipticity * ‖first - second‖ ^ 2 ≤ inner ℝ (flux point first - flux point second) (first - second))
    (hlip : ∀ point ∈ controlled, ∀ first second,
      ‖flux point first - flux point second‖ ≤ lipschitz * ‖first - second‖)
    (hspatial : ∀ first ∈ controlled, ∀ second ∈ controlled, ∀ vector,
      ‖flux first vector - flux second vector‖ ≤ commutator * ‖first - second‖ * ‖vector‖)
    (region : Set SpatialPoint) (hregion : MeasurableSet region)
    (cutoff outerCutoff : SpatialPoint → ℝ)
    (hcutoff : IsTestFn region cutoff) (houter : IsTestFn region outerCutoff)
    (direction : SpatialIndex) (step : ℝ) (hstep : step ≠ 0)
    (hadmissible : ShiftAdmissible region cutoff outerCutoff direction step)
    (function : H01 region) (fluxComponents : SpatialIndex → L2D region) (forcing : L2D region)
    (gradientBound : ℝ) (hgradientBound : 0 ≤ gradientBound)
    (hgradient : ∀ point, ‖gradient cutoff point‖ ≤ gradientBound)
    (hcontrolled : ∀ point ∈ tsupport cutoff, point ∈ controlled ∧ point + hshift direction step ∈ controlled)
    (hflux : ∀ᵐ point ∂volume.restrict region,
      vectorOfClasses fluxComponents point = flux point
        (vectorOfClasses (fun index => (function : H1amb region) index.succ) point))
    (hweak : (∑ index : Fin 3, inner ℝ (fluxComponents index)
      ((evansTest hregion hcutoff houter hadmissible function : H1amb region) index.succ)) =
      inner ℝ forcing ((evansTest hregion hcutoff houter hadmissible function : H1amb region) 0)) :
    ellipticity / 4 * (∑ index : Fin 3, ‖mulTest hcutoff
      (diffQuotD direction step hregion ((function : H1amb region) index.succ))‖ ^ 2) ≤
      (hcutoff.supNorm ^ 2 / ellipticity + 1) * ‖forcing‖ ^ 2 +
      (commutator ^ 2 / ellipticity + commutator) * hcutoff.supNorm ^ 2 *
        (∑ index : Fin 3, ‖(function : H1amb region) index.succ‖ ^ 2) +
      ((4 * lipschitz ^ 2 / ellipticity + commutator) * gradientBound ^ 2 +
        (isTestFn_mul hcutoff hcutoff).partialSupNorm direction ^ 2) *
          ‖(function : H1amb region) direction.succ‖ ^ 2 := by
  let components (index : SpatialIndex) := (function : H1amb region) index.succ
  have hsquareSupport : tsupport (fun point => cutoff point * cutoff point) = tsupport cutoff := by
    apply congrArg closure
    ext point
    change (cutoff point * cutoff point ≠ 0) ↔ cutoff point ≠ 0
    simp
  have hcontrolled' : ∀ point ∈ tsupport cutoff, point ∈ controlled ∧
      point + hshift direction step ∈ controlled ∧ point + hshift direction step ∈ region := by
    intro point hpoint
    exact ⟨(hcontrolled point hpoint).1, (hcontrolled point hpoint).2,
      hadmissible.shift_in point (by rwa [hsquareSupport])⟩
  have htranslated := translated_flux_bounds hregion hcutoff direction step hstep components
    fluxComponents flux ellipticity lipschitz commutator hellipticity hlipschitz hcommutator hflux
    hcontrolled' hmonotone hlip hspatial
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

theorem exists_second_weak_derivatives_of_nonlinear_flux
    (center : SpatialPoint) (radius : ℝ)
    (flux : SpatialPoint → SpatialPoint → SpatialPoint)
    (ellipticity lipschitz commutator : ℝ)
    (hellipticity : 0 < ellipticity) (hlipschitz : 0 ≤ lipschitz) (hcommutator : 0 ≤ commutator)
    (hzero : ∀ point ∈ closedBall center radius, flux point 0 = 0)
    (hmonotone : ∀ point ∈ closedBall center radius, ∀ first second,
      ellipticity * ‖first - second‖ ^ 2 ≤ inner ℝ (flux point first - flux point second) (first - second))
    (hlip : ∀ point ∈ closedBall center radius, ∀ first second,
      ‖flux point first - flux point second‖ ≤ lipschitz * ‖first - second‖)
    (hspatial : ∀ first ∈ closedBall center radius, ∀ second ∈ closedBall center radius, ∀ vector,
      ‖flux first vector - flux second vector‖ ≤ commutator * ‖first - second‖ * ‖vector‖)
    (hmeasurable : ∀ graph : H1amb (ball center radius), AEStronglyMeasurable
      (fun point => flux point (vectorOfClasses (fun index => graph index.succ) point))
      (volume.restrict (ball center radius)))
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (forcing : L2D (ball center radius))
    (hequation : ∀ test : H01 (ball center radius),
      (∫ point in ball center radius, inner ℝ
        (flux point (vectorOfClasses (fun index => graph index.succ) point))
        (vectorOfClasses (fun index => (test : H1amb (ball center radius)) index.succ) point)) =
        inner ℝ forcing ((test : H1amb (ball center radius)) 0))
    {compact : Set SpatialPoint} (hcompact : IsCompact compact) (hinside : compact ⊆ ball center radius) :
    ∀ direction index : SpatialIndex, ∃ derivative : L2D compact,
      HasWeakDerivOn compact direction
        (restrictL2 (Ω := compact) (extendL2 isOpen_ball.measurableSet (graph index.succ))) derivative := by
  classical
  let region := ball center radius
  have hregion : IsOpen region := isOpen_ball
  have hfluxClass (current : H1amb region) :
      ∃ components : SpatialIndex → L2D region, vectorOfClasses components =ᵐ[volume.restrict region]
        fun point => flux point (vectorOfClasses (fun index => current index.succ) point) := by
    have hLp : MemLp (fun point => flux point (vectorOfClasses (fun index => current index.succ) point))
        2 (volume.restrict region) := by
      apply (Lp.memLp (vectorOfClasses (fun index => current index.succ))).of_le_mul
        (c := lipschitz) (hmeasurable current)
      filter_upwards [ae_restrict_mem hregion.measurableSet] with point hpoint
      have hbound := hlip point (ball_subset_closedBall hpoint)
        (vectorOfClasses (fun index => current index.succ) point) 0
      simpa only [hzero point (ball_subset_closedBall hpoint), sub_zero] using hbound
    let value := hLp.toLp (fun point => flux point (vectorOfClasses (fun index => current index.succ) point))
    let components := EllipticPdes.H1Graph.lpPiLpEquiv (volume.restrict region) value
    have hvector : vectorOfClasses components = value :=
      (EllipticPdes.H1Graph.lpPiLpEquiv (volume.restrict region)).symm_apply_apply value
    refine ⟨components, ?_⟩
    rw [hvector]
    exact hLp.coeFn_toLp
  let tower := cutoffTowerOfIsCompactSubsetIsOpen hcompact hregion hinside
  obtain ⟨localization, hlocalization, hlocalizationOne, _⟩ :=
    exists_isTestFn_one_nhdsSet_of_isCompact tower.hθ.hasCompactSupport hregion tower.hθ.tsupport_subset
  let localized : H01 region :=
    ⟨cutoffMul hlocalization graph, cutoffMul_mem_H01_of_mem_W12 hregion hlocalization hgraph⟩
  obtain ⟨originalFlux, horiginalFlux⟩ := hfluxClass graph
  obtain ⟨localizedFlux, hlocalizedFlux⟩ := hfluxClass (localized : H1amb region)
  have hweak (test : H01 region) :
      (∑ index : Fin 3, inner ℝ (originalFlux index) ((test : H1amb region) index.succ)) =
        inner ℝ forcing ((test : H1amb region) 0) := by
    rw [← vectorOfClasses_inner, L2.inner_def]
    refine (integral_congr_ae ?_).trans (hequation test)
    filter_upwards [horiginalFlux] with point hpoint
    rw [hpoint]
  have hgradientContinuous : Continuous (gradient tower.ξ) := by
    change Continuous (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ tower.ξ point))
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
        (∑ derivative : Fin 3, ‖(localized : H1amb region) derivative.succ‖ ^ 2) +
      ((4 * lipschitz ^ 2 / ellipticity + commutator) * gradientBound ^ 2 +
        (isTestFn_mul tower.hξ tower.hξ).partialSupNorm index ^ 2) *
          ‖(localized : H1amb region) index.succ‖ ^ 2)
  have hquotientEnergy (step : ℝ) (hstep : step ≠ 0) (hsmall : |step| < margin) :
      (∑ derivative : Fin 3, ‖mulTest tower.hξ
        (diffQuotD index step hregion.measurableSet ((localized : H1amb region) derivative.succ))‖ ^ 2) ≤
        energyBound := by
    have htest := hadmissible index step hsmall
    have hlocalizedEquation := localized_evans_equation hregion tower.hξ tower.hθ hlocalization
      hlocalizationOne htest graph hgraph originalFlux localizedFlux forcing flux
      horiginalFlux hlocalizedFlux hweak
    have hcontrolled : ∀ point ∈ tsupport tower.ξ, point ∈ closedBall center radius ∧
        point + hshift index step ∈ closedBall center radius := by
      intro point hpoint
      exact ⟨ball_subset_closedBall (tower.hξ.tsupport_subset hpoint),
        ball_subset_closedBall (tower.hmargin index step (hsmall.trans_le hmarginTower)
          point (tower.tsupport_xi_subset hpoint))⟩
    have hbound := nonlinear_discrete_energy flux (closedBall center radius)
      ellipticity lipschitz commutator hellipticity hlipschitz hcommutator hmonotone hlip hspatial
      region hregion.measurableSet tower.ξ tower.θ tower.hξ tower.hθ index step hstep htest
      localized localizedFlux forcing gradientBound hgradientBound hgradient hcontrolled
      hlocalizedFlux hlocalizedEquation
    dsimp only [energyBound]
    rw [div_mul_eq_mul_div, le_div_iff₀ hellipticity]
    linarith
  have hshiftInside (step : ℝ) (hsmall : |step| < margin) :
      ∀ point ∈ tsupport tower.ξ, point + hshift index step ∈ region := by
    intro point hpoint
    exact tower.hmargin index step (hsmall.trans_le hmarginTower)
      point (tower.tsupport_xi_subset hpoint)
  obtain ⟨secondGraph, _hsecondGraph, _hsecondValue, hsecondWeak⟩ :=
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

end JSPPenrose.NonlinearEvans
