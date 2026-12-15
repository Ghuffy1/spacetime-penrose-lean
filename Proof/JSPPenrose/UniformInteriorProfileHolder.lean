module

public import JSPPenrose.UniformInteriorProfileBounds
public import JSPPenrose.UniformC1GradientHolder
public import JSPPenrose.PartialHolderDerivative

/-! Shared C1 input bounds yield a common interior modulus for the original profile representative. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.CoupledWarp

open Filter MeasureTheory Metric Set
open scoped Topology BigOperators RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity NonlinearEvans

theorem exists_uniform_interior_profile_holder
    (center : SpatialPoint) (radius scale : ℝ) (hradius : 0 < radius) (hscale : 0 < scale)
    (valueBound slopeBound matrixLower matrixBound densityLower densityBound matrixLip densityLip prescribedLip forcingBound : ℝ)
    (hvalueBound : 0 ≤ valueBound) (hslopeBound : 0 ≤ slopeBound)
    (hmatrixLower : 0 < matrixLower) (hmatrixBound : 0 ≤ matrixBound)
    (hdensityLower : 0 < densityLower) (hdensityBound : 0 ≤ densityBound)
    (hmatrixLip : 0 ≤ matrixLip) (hdensityLip : 0 ≤ densityLip) (hprescribedLip : 0 ≤ prescribedLip)
    (hforcingBound : 0 ≤ forcingBound) :
    ∃ exponent > (0 : ℝ), exponent ≤ 1 ∧ ∃ constant ≥ (0 : ℝ),
      ∀ (matrix : TensorField) (density prescribed : SpatialPoint → ℝ),
      Continuous matrix → (∀ point, (matrix point).PosSemidef) →
      Continuous density → Continuous prescribed →
      (∀ point ∈ closedBall center radius, (matrix point).PosDef) →
      (∀ point ∈ closedBall center radius, ‖matrix point‖ ≤ matrixBound) →
      (∀ point ∈ closedBall center radius, ∀ vector : SpatialPoint,
        matrixLower * ‖vector‖ ^ 2 ≤ inner ℝ vector (Elliptic.matrixCLM (matrix point) vector)) →
      (∀ point ∈ closedBall center radius, densityLower ≤ density point) →
      (∀ point ∈ closedBall center radius, |density point| ≤ densityBound) →
      (∀ first ∈ closedBall center radius, ∀ second ∈ closedBall center radius,
        ‖matrix first - matrix second‖ ≤ matrixLip * ‖first - second‖) →
      (∀ first ∈ closedBall center radius, ∀ second ∈ closedBall center radius,
        |density first - density second| ≤ densityLip * ‖first - second‖) →
      (∀ first ∈ closedBall center radius, ∀ second ∈ closedBall center radius,
        |prescribed first - prescribed second| ≤ prescribedLip * ‖first - second‖) →
      (∀ point ∈ closedBall center radius, |prescribed point| ≤ valueBound) →
      ∀ graph : H1amb (ball center radius), graph ∈ W12 (ball center radius) →
      (∀ᵐ point ∂volume.restrict (ball center radius),
        ‖vectorOfClasses (fun row => graph row.succ) point‖ ≤ slopeBound) →
      ∀ forcing : L2D (ball center radius),
      (∀ᵐ point ∂volume.restrict (ball center radius), |forcing point| ≤ forcingBound) →
      (∀ test : SpatialPoint → ℝ, IsTestFn (ball center radius) test →
        (∫ point in ball center radius, inner ℝ
          (metricViscousProfileFlux scale hscale (fun point => positiveMatrixFrame (matrix point))
            density prescribed 0 point (vectorOfClasses (fun row => graph row.succ) point)) (gradient test point)) =
          ∫ point in ball center radius, forcing point * test point) →
      ∀ representative : SpatialPoint → ℝ,
      ContDiffOn ℝ 1 representative (ball center radius) →
      (representative =ᵐ[volume.restrict (ball center radius)] graph 0) →
      (∀ direction, ∀ first ∈ ball center (radius / 4), ∀ second ∈ ball center (radius / 4),
        |partialD direction representative second - partialD direction representative first| ≤
          constant * dist second first ^ exponent) ∧
      ∀ first ∈ ball center (radius / 4), ∀ second ∈ ball center (radius / 4),
        ‖fderiv ℝ representative second - fderiv ℝ representative first‖ ≤
          (3 * constant) * dist second first ^ exponent := by
  obtain ⟨ellipticity, hellipticity, vectorLip, hvectorLip, spatialLip, hspatialLip, hstructure⟩ :=
    exists_uniform_interior_profile_bounds scale hscale valueBound slopeBound matrixLower matrixBound
      densityLower densityBound matrixLip densityLip prescribedLip hvalueBound hslopeBound
      hmatrixLower hmatrixBound hdensityLower hdensityBound hmatrixLip hdensityLip hprescribedLip
  obtain ⟨rawExponent, hrawExponent, rawConstant, hrawConstant, hholder⟩ := exists_uniform_C1_gradient_holder
    center radius ellipticity (max vectorLip ellipticity) spatialLip forcingBound slopeBound
    hradius hellipticity (hvectorLip.trans (le_max_left _ _)) (le_max_right _ _)
    hspatialLip hforcingBound hslopeBound
  let exponent := min rawExponent 1
  let diameter := max 1 (radius / 2)
  let constant := rawConstant * diameter ^ (rawExponent - exponent)
  have hexponent : 0 < exponent := lt_min hrawExponent (by norm_num)
  have hexponentRaw : exponent ≤ rawExponent := min_le_left _ _
  have hexponentOne : exponent ≤ 1 := min_le_right _ _
  have hdiameter : 0 < diameter := zero_lt_one.trans_le (le_max_left _ _)
  have hconstant : 0 ≤ constant := mul_nonneg hrawConstant (Real.rpow_nonneg hdiameter.le _)
  have hpower (first : SpatialPoint) (hfirst : first ∈ ball center (radius / 4))
      (second : SpatialPoint) (hsecond : second ∈ ball center (radius / 4)) :
      dist second first ^ rawExponent ≤ diameter ^ (rawExponent - exponent) * dist second first ^ exponent := by
    have hdistance : dist second first ≤ diameter := by
      have htriangle := dist_triangle second center first
      rw [dist_comm center first] at htriangle
      have hhalf : dist second first ≤ radius / 2 := by
        linarith [mem_ball.mp hfirst, mem_ball.mp hsecond]
      exact hhalf.trans (le_max_right _ _)
    by_cases hzero : dist second first = 0
    · simp only [hzero, Real.zero_rpow hrawExponent.ne', Real.zero_rpow hexponent.ne', mul_zero, le_refl]
    · have hpositive : 0 < dist second first := lt_of_le_of_ne dist_nonneg (Ne.symm hzero)
      calc
        _ = dist second first ^ (rawExponent - exponent) * dist second first ^ exponent := by
          rw [← Real.rpow_add hpositive]
          congr 1
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow dist_nonneg hdistance (sub_nonneg.mpr hexponentRaw))
          (Real.rpow_nonneg dist_nonneg _)
  refine ⟨exponent, hexponent, hexponentOne, constant, hconstant, ?_⟩
  intro matrix density prescribed hmatrixContinuous hsemidefinite hdensityContinuous hprescribedContinuous
    hpositive hmatrix hcoercive hdensityLowerAt hdensity hmatrixDistance hdensityDistance
    hprescribedDistance hprescribed graph hgraph hgradient forcing hforcing hweak
    representative hregular hvalue
  let domain := ball center radius
  let frame := fun point => positiveMatrixFrame (matrix point)
  let flux := metricProfileEllipticExtension scale hscale frame density prescribed slopeBound
  let vector := vectorOfClasses (fun row => graph row.succ)
  obtain ⟨hmonotone, hlipschitz, hspatial⟩ := hstructure (closedBall center radius) matrix density prescribed
    hsemidefinite hpositive hmatrix hcoercive hdensityLowerAt hdensity hmatrixDistance hdensityDistance
    hprescribedDistance hprescribed
  have hframeContinuous : Continuous frame :=
    positiveMatrixFrame_continuous matrix hmatrixContinuous hsemidefinite
  have hfluxContinuous : Continuous (Function.uncurry flux) :=
    metricProfileEllipticExtension_continuous scale hscale frame hframeContinuous density prescribed
      hdensityContinuous hprescribedContinuous slopeBound
  have hfluxZero (point : SpatialPoint) : flux point 0 = 0 :=
    metricProfileEllipticExtension_zero scale hscale frame density prescribed slopeBound point
  have hfluxMem : MemLp (fun point => flux point (vector point)) 2 (volume.restrict domain) := by
    have hmeasurable : AEStronglyMeasurable (fun point => flux point (vector point)) (volume.restrict domain) := (hfluxContinuous.measurable.comp
      (measurable_id.prodMk (Lp.stronglyMeasurable vector).measurable)).aestronglyMeasurable
    apply (Lp.memLp vector).of_le_mul (c := vectorLip) hmeasurable
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hpoint
    have bd : ‖flux point (vector point) - flux point 0‖ ≤ vectorLip * ‖vector point - 0‖ :=
      hlipschitz point (ball_subset_closedBall hpoint) (vector point) 0
    simpa only [hfluxZero, sub_zero] using bd
  let originalFlux := hfluxMem.toLp (fun point => flux point (vector point))
  obtain ⟨source, hsource, hsourceBound, hsourceAE⟩ := bounded_source_representative
    (Lp.stronglyMeasurable forcing).measurable hforcingBound hforcing
  have hfluxEqual : ∀ᵐ point ∂volume.restrict domain,
      flux point (vector point) = metricViscousProfileFlux scale hscale frame density prescribed 0 point (vector point) := by
    filter_upwards [hgradient] with point hpoint
    exact metricProfileEllipticExtension_eq scale hscale frame density prescribed slopeBound hslopeBound
      point (vector point) hpoint
  have hweakOriginal (test : SpatialPoint → ℝ) (htest : IsTestFn domain test) :
      (∫ point in domain, inner ℝ (originalFlux point) (gradient test point)) =
        ∫ point in domain, source point * test point := by
    calc
      _ = ∫ point in domain, inner ℝ
          (metricViscousProfileFlux scale hscale frame density prescribed 0 point (vector point))
          (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [hfluxMem.coeFn_toLp, hfluxEqual] with point hrepresentative hactual
        rw [hrepresentative, hactual]
      _ = ∫ point in domain, forcing point * test point := hweak test htest
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hsourceAE] with point hpoint
        rw [hpoint]
  have hpartial := ManifoldMixedGraph.coordinate_partials_eq_of_mem_W12 isOpen_ball graph hgraph
    representative hregular hvalue.symm
  have hgradientAE : gradient representative =ᵐ[volume.restrict domain] vector := by
    filter_upwards [vectorOfClasses_ae (fun row => graph row.succ), ae_all_iff.mpr hpartial]
      with point hvector hpartials
    rw [hvector]
    ext direction
    exact (gradient_coordinate_apply representative point direction).trans (hpartials direction).symm
  have hgradientNorm : ∀ᵐ point ∂volume.restrict domain, ‖gradient representative point‖ ≤ slopeBound := by
    filter_upwards [hgradientAE, hgradient] with point hequal hbound
    simpa only [hequal] using hbound
  have hgradientContinuous : ContinuousOn (fun point => ‖gradient representative point‖) domain :=
    ((InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (hregular.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)).norm
  have hminimumAE : (fun point => min (‖gradient representative point‖) slopeBound)
      =ᵐ[volume.restrict domain] (fun point => ‖gradient representative point‖) :=
    hgradientNorm.mono fun _ hpoint => min_eq_left hpoint
  have hminimum := Measure.eqOn_open_of_ae_eq hminimumAE isOpen_ball
    (continuous_min.comp_continuousOn (hgradientContinuous.prodMk continuousOn_const)) hgradientContinuous
  have hgradientPoint (point : SpatialPoint) (hpoint : point ∈ domain) :
      ‖gradient representative point‖ ≤ slopeBound := by
    by_contra hnot
    have hstrict : slopeBound < ‖gradient representative point‖ := lt_of_not_ge hnot
    have hpointEq : min ‖gradient representative point‖ slopeBound = ‖gradient representative point‖ := hminimum hpoint
    rw [min_eq_right hstrict.le] at hpointEq
    exact hstrict.ne hpointEq
  have hpartialHolder := hholder graph hgraph representative hregular hvalue hgradientPoint flux
    hfluxContinuous.measurable hmonotone
    (fun point hpoint first second => (hlipschitz point hpoint first second).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    hspatial originalFlux hfluxMem.coeFn_toLp source hsource hsourceBound hweakOriginal
  have hnormalizedHolder : ∀ direction, ∀ first ∈ ball center (radius / 4),
      ∀ second ∈ ball center (radius / 4),
        |partialD direction representative second - partialD direction representative first| ≤
          constant * dist second first ^ exponent := by
    intro direction first hfirst second hsecond
    exact (hpartialHolder direction first hfirst second hsecond).trans
      ((mul_le_mul_of_nonneg_left (hpower first hfirst second hsecond) hrawConstant).trans_eq
        (by dsimp only [constant]; ring))
  exact ⟨hnormalizedHolder, fderiv_holder_bound_of_partialD_bound representative
    (ball center (radius / 4)) exponent constant hnormalizedHolder⟩

end JSPPenrose.CoupledWarp
