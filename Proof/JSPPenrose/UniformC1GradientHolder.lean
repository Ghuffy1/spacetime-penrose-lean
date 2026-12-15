module

public import JSPPenrose.BoundedC1GraphEstimates
public import JSPPenrose.IntrinsicH1CoordinatePartials

/-! A common C1 gradient bound and common flux bounds give a common interior gradient modulus. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem exists_uniform_C1_gradient_holder
    (center : SpatialPoint)
    (radius ellipticity coefficientBound spatialBound sourceBound gradientBound : ℝ)
    (hradius : 0 < radius) (hellipticity : 0 < ellipticity)
    (hcoefficientBound : 0 ≤ coefficientBound) (hellipticityBound : ellipticity ≤ coefficientBound)
    (hspatialBound : 0 ≤ spatialBound) (hsourceBound : 0 ≤ sourceBound)
    (hgradientBound : 0 ≤ gradientBound) :
    ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ (0 : ℝ),
      ∀ (graph : H1amb (ball center radius)), graph ∈ W12 (ball center radius) →
      ∀ representative : SpatialPoint → ℝ, ContDiffOn ℝ 1 representative (ball center radius) →
      (representative =ᵐ[volume.restrict (ball center radius)] graph 0) →
      (∀ point ∈ ball center radius, ‖gradient representative point‖ ≤ gradientBound) →
      ∀ flux : SpatialPoint → SpatialPoint → SpatialPoint, Measurable (Function.uncurry flux) →
      (∀ point ∈ closedBall center radius, ∀ first second,
        ellipticity * ‖first - second‖ ^ 2 ≤
          inner ℝ (flux point first - flux point second) (first - second)) →
      (∀ point ∈ closedBall center radius, ∀ first second,
        ‖flux point first - flux point second‖ ≤ coefficientBound * ‖first - second‖) →
      (∀ first ∈ closedBall center radius, ∀ second ∈ closedBall center radius, ∀ vector,
        ‖flux first vector - flux second vector‖ ≤ spatialBound * ‖first - second‖ * ‖vector‖) →
      ∀ originalFlux : Lp SpatialPoint 2 (volume.restrict (ball center radius)),
      (originalFlux =ᵐ[volume.restrict (ball center radius)] fun point =>
        flux point (vectorOfClasses (fun index => graph index.succ) point)) →
      ∀ source : SpatialPoint → ℝ, Measurable source →
      (∀ point, |source point| ≤ sourceBound) →
      (∀ test : SpatialPoint → ℝ, IsTestFn (ball center radius) test →
        (∫ point in ball center radius, inner ℝ (originalFlux point) (gradient test point)) =
          ∫ point in ball center radius, source point * test point) →
      ∀ direction : SpatialIndex, ∀ first ∈ ball center (radius / 4),
        ∀ second ∈ ball center (radius / 4),
          |partialD direction representative second - partialD direction representative first| ≤
            constant * dist second first ^ exponent := by
  let domain := ball center radius
  let region := ball center (radius / 2)
  let controlled := closedBall center (3 * radius / 4)
  have hhalf : 0 < radius / 2 := half_pos hradius
  have hcontrolledDomain : controlled ⊆ domain := closedBall_subset_ball (by linarith)
  have hsubset : region ⊆ domain := ball_subset_ball (by linarith)
  have hcontrolled : region ⊆ controlled :=
    (ball_subset_ball (by linarith : radius / 2 ≤ 3 * radius / 4)).trans ball_subset_closedBall
  obtain ⟨cutoff, hcutoff, hone, _⟩ := exists_isTestFn_one_nhdsSet_of_isCompact
    (isCompact_closedBall center (3 * radius / 4)) isOpen_ball hcontrolledDomain
  obtain ⟨margin, hmargin, hmarginProperty⟩ := exists_margin_of_isCompact_subset_isOpen
    (isCompact_closedBall center (radius / 2)) isOpen_ball
      (closedBall_subset_ball (by linarith : radius / 2 < 3 * radius / 4))
  have hshiftControlled : ∀ direction step, |step| < margin → ∀ point ∈ region,
      point + hshift direction step ∈ controlled := by
    intro direction step hsmall point hpoint
    exact ball_subset_closedBall (hmarginProperty direction step hsmall point (ball_subset_closedBall hpoint))
  have hshiftDomain : ∀ direction step, |step| < margin → ∀ point ∈ region,
      point + hshift direction step ∈ domain :=
    fun direction step hsmall point hpoint => hcontrolledDomain (hshiftControlled direction step hsmall point hpoint)
  let : IsFiniteMeasure (volume.restrict region) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  let gradientNormBound := (measureUnivNNReal (volume.restrict region) : ℝ) ^ (1 / 6 : ℝ) * gradientBound
  have hgradientNormBound : 0 ≤ gradientNormBound := by dsimp only [gradientNormBound]; positivity
  obtain ⟨exponent, hexponent, constant, hconstant, hholder⟩ :=
    exists_uniform_translated_gradient_holder center (radius / 2) ellipticity coefficientBound
      spatialBound sourceBound gradientNormBound gradientBound hhalf hellipticity hcoefficientBound
      hellipticityBound hspatialBound hsourceBound hgradientNormBound hgradientBound
  refine ⟨exponent, hexponent, constant, hconstant, ?_⟩
  intro graph hgraph representative hregular hvalue hgradient flux hflux hmonotone hlipschitz hspatial
    originalFlux horiginalFlux source hsource hsourcePointwise hweak direction
  have hpartials := ManifoldMixedGraph.coordinate_partials_eq_of_mem_W12 isOpen_ball graph hgraph
    representative hregular hvalue.symm
  have hgradientAE : vectorOfClasses (fun index => graph index.succ)
      =ᵐ[volume.restrict domain] gradient representative := by
    filter_upwards [vectorOfClasses_ae (fun index => graph index.succ), ae_all_iff.mpr hpartials]
      with point hvector hpartial
    rw [hvector]
    ext index
    exact (hpartial index).trans (gradient_coordinate_apply representative point index).symm
  have hgradientRegion : ∀ᵐ point ∂volume.restrict region,
      ‖vectorOfClasses (fun index => graph index.succ) point‖ ≤ gradientBound := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubset hgradientAE,
      ae_restrict_mem isOpen_ball.measurableSet] with point hequal hpoint
    rw [hequal]
    exact hgradient point (hsubset hpoint)
  obtain ⟨hgradientSix, hgradientNorm⟩ := gradient_six_norm_bound_of_ae_bound region _
    ((Lp.memLp (vectorOfClasses (fun index => graph index.succ))).mono_measure
      (Measure.restrict_mono hsubset le_rfl)).aestronglyMeasurable
    gradientBound hgradientBound hgradientRegion
  have hspatialShift : ∀ step, |step| < margin → ∀ point ∈ region,
      ‖flux (point + hshift direction step) (vectorOfClasses (fun index => graph index.succ) point) -
        flux point (vectorOfClasses (fun index => graph index.succ) point)‖ ≤
          spatialBound * |step| * ‖vectorOfClasses (fun index => graph index.succ) point‖ := by
    intro step hsmall point hpoint
    have h := hspatial (point + hshift direction step)
      (ball_subset_closedBall (hshiftDomain direction step hsmall point hpoint)) point
      (ball_subset_closedBall (hsubset hpoint)) (vectorOfClasses (fun index => graph index.succ) point)
    simpa only [add_sub_cancel_left, hshift, norm_smul, Real.norm_eq_abs,
      EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one] using h
  obtain ⟨partialRepresentative, hcontinuous, hpartialValue, hmodulus⟩ :=
    hholder domain controlled isOpen_ball hsubset hcontrolled graph hgraph cutoff hcutoff hone
      flux hflux originalFlux horiginalFlux source hsource hsourcePointwise hweak direction margin hmargin
      (hshiftDomain direction) (hshiftControlled direction)
      (fun step hsmall point hpoint => hmonotone _
        (ball_subset_closedBall (hshiftDomain direction step hsmall point hpoint)))
      (fun step hsmall point hpoint => hlipschitz _
        (ball_subset_closedBall (hshiftDomain direction step hsmall point hpoint)))
      hspatialShift hgradientSix hgradientNorm
      (fun step hstep hsmall => interior_difference_bound_of_C1_representative domain region
        isOpen_ball isOpen_ball.measurableSet hsubset (convex_ball center radius) graph representative
        hregular hvalue gradientBound hgradientBound hgradient direction step hstep
        (hshiftDomain direction step hsmall))
  have hquarter : (radius / 2) / 2 = radius / 4 := by ring
  rw [hquarter] at hcontinuous hpartialValue hmodulus
  have hpartialContinuous : ContinuousOn (partialD direction representative) (ball center (radius / 4)) :=
    ((hregular.mono (ball_subset_ball (by linarith))).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const
  have hequal : EqOn partialRepresentative (partialD direction representative) (ball center (radius / 4)) :=
    Measure.eqOn_open_of_ae_eq
      (hpartialValue.trans (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith))
        (hpartials direction))) isOpen_ball hcontinuous hpartialContinuous
  intro first hfirst second hsecond
  simpa only [hequal hfirst, hequal hsecond] using hmodulus first hfirst second hsecond

end

end JSPPenrose.NonlinearEvans
