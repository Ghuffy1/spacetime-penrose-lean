import JSPPenrose.ProfileHessianGrowth
import JSPPenrose.UniformInteriorProfileHolder

/-! Hessian mass on inner balls for a fixed coordinate metric, uniformly over bounded Lipschitz prescriptions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise
open JSPPenrose.CoupledWarp EllipticPdes.Embedding

theorem exists_uniform_interior_hessian_growth
    (center : SpatialPoint) (radius scale : ℝ) (hradius : 0 < radius) (hscale : 0 < scale)
    (valueBound slopeBound matrixLower matrixBound densityLower densityBound matrixLip densityLip prescribedLip forcingBound : ℝ)
    (hvalueBound : 0 ≤ valueBound) (hslopeBound : 0 ≤ slopeBound)
    (hmatrixLower : 0 < matrixLower) (hmatrixBound : 0 ≤ matrixBound)
    (hdensityLower : 0 < densityLower) (hdensityBound : 0 ≤ densityBound)
    (hmatrixLip : 0 ≤ matrixLip) (hdensityLip : 0 ≤ densityLip) (hprescribedLip : 0 ≤ prescribedLip)
    (hforcingBound : 0 ≤ forcingBound)
    (matrix : TensorField) (density : SpatialPoint → ℝ)
    (hmatrixContinuous : Continuous matrix) (hsemidefinite : ∀ x, (matrix x).PosSemidef)
    (hdensityContinuous : Continuous density) :
    ∃ a > (0:ℝ), a ≤ radius/8 ∧ a ≤ 1 ∧ ∃ L > (0:ℝ),
      ∀ prescribed : SpatialPoint → ℝ, Continuous prescribed →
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
      ∀ c ∈ ball center (radius/8), ChartHessianGrowth representative c a L := by
  obtain ⟨ellipticity, hellipticity, vectorLip, _hvectorLip, spatialLip, hspatialLip, hstructure⟩ :=
    exists_uniform_interior_profile_bounds scale hscale valueBound slopeBound matrixLower matrixBound
      densityLower densityBound matrixLip densityLip prescribedLip hvalueBound hslopeBound
      hmatrixLower hmatrixBound hdensityLower hdensityBound hmatrixLip hdensityLip hprescribedLip
  let frame := fun point => positiveMatrixFrame (matrix point)
  have hframeContinuous : Continuous frame :=
    positiveMatrixFrame_continuous matrix hmatrixContinuous hsemidefinite
  obtain ⟨a,ha,ha8,ha1,L,hL,growth⟩ := profile_hessian_growth center radius ellipticity
    (max vectorLip ellipticity) spatialLip forcingBound slopeBound hradius hellipticity
    (le_max_right _ _) hspatialLip hforcingBound hslopeBound scale hscale frame density
    slopeBound valueBound prescribedLip hframeContinuous hdensityContinuous hprescribedLip
  refine ⟨a,ha,ha8,ha1,L,hL,?_⟩
  intro prescribed hprescribedContinuous
    hpositive hmatrix hcoercive hdensityLowerAt hdensity hmatrixDistance hdensityDistance
    hprescribedDistance hprescribed graph hgraph hgradient forcing hforcing hweak
    representative hregular hvalue
  let domain := ball center radius
  let flux := metricProfileEllipticExtension scale hscale frame density prescribed slopeBound
  let vector := vectorOfClasses (fun row => graph row.succ)
  obtain ⟨hmonotone, hlipschitz, hspatial⟩ := hstructure (closedBall center radius) matrix density prescribed
    hsemidefinite hpositive hmatrix hcoercive hdensityLowerAt hdensity hmatrixDistance hdensityDistance
    hprescribedDistance hprescribed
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
  apply growth representative prescribed hprescribed hprescribedDistance
  exact ⟨graph,hgraph,hregular,hvalue,hgradientPoint,
    hfluxContinuous.measurable,hmonotone,
    (fun point hpoint first second => (hlipschitz point hpoint first second).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))),
    hspatial,originalFlux,hfluxMem.coeFn_toLp,source,hsource,hsourceBound,hweakOriginal⟩

end JSPPenrose.CompactFlatHessian
