module

public import JSPPenrose.NonlinearFluxH2
public import JSPPenrose.CoordinateWeakHessian
public import JSPPenrose.ArtificialDirichletWeakReflection
public import JSPPenrose.CoordinateWeakSourceH1
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
A linear divergence equation with C1 positive coefficients has an actual
L2 weak Hessian on smaller balls. The scalar forcing is derived from the
C1 vector source, and the Hessian belongs to the given representative.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal RealInnerProductSpace Topology
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

private theorem source_integration_by_parts
    (center : SpatialPoint) (radius : ℝ) (source : SpatialPoint → SpatialPoint)
    (hsource : ∀ point ∈ closedBall center radius, ContDiffAt ℝ 1 source point)
    (test : SpatialPoint → ℝ) (htest : IsTestFn (ball center radius) test) :
    (∑ index : SpatialIndex, ∫ point in ball center radius,
      source point index * partialD index test point) =
      ∫ point in ball center radius,
        (-(∑ index : SpatialIndex, partialD index (fun other => source other index) point)) *
          test point := by
  let domain := ball center radius
  have hentry (index : SpatialIndex) (point : SpatialPoint)
      (hpoint : point ∈ closedBall center radius) :
      ContDiffAt ℝ 1 (fun other => source other index) point :=
    (EuclideanSpace.proj (𝕜 := ℝ) index).contDiff.contDiffAt.comp point (hsource point hpoint)
  have hentryOn (index : SpatialIndex) :
      ContDiffOn ℝ 1 (fun point => source point index) domain :=
    fun point hpoint => (hentry index point (ball_subset_closedBall hpoint)).contDiffWithinAt
  have hpartialContinuous (index : SpatialIndex) :
      ContinuousOn (partialD index (fun point => source point index)) (closedBall center radius) := by
    intro point hpoint
    exact ((hentry index point hpoint).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const |>.continuousWithinAt
  have hpartialMem (index : SpatialIndex) :
      MemLp (partialD index (fun point => source point index)) 2 (volume.restrict domain) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact isOpen_ball.measurableSet
      (isCompact_closedBall center radius) ball_subset_closedBall (hpartialContinuous index) 2
  have hparts (index : SpatialIndex) :
      (∫ point in domain, source point index * partialD index test point) =
        -(∫ point in domain, partialD index (fun other => source other index) point * test point) := by
    have hweak := EllipticPdes.hasWeakFDerivOn_fderiv
      (Ω := ⟨domain, isOpen_ball⟩) (μ := volume) (hentryOn index)
    have hidentity := (hweak (EuclideanSpace.single index (1 : ℝ))).integral_eq
      htest.contDiff htest.hasCompactSupport htest.tsupport_subset
    have hleft (point : SpatialPoint) (hpoint : point ∉ domain) :
        source point index * partialD index test point = 0 := by
      have hzero := fderiv_of_notMem_tsupport ℝ
        (fun hmem => hpoint (htest.tsupport_subset hmem))
      simp only [partialD, hzero, _root_.zero_apply, mul_zero]
    have hright (point : SpatialPoint) (hpoint : point ∉ domain) :
        partialD index (fun other => source other index) point * test point = 0 := by
      rw [image_eq_zero_of_notMem_tsupport
        (fun hmem => hpoint (htest.tsupport_subset hmem)), mul_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hleft,
      setIntegral_eq_integral_of_forall_compl_eq_zero hright]
    simpa only [partialD, smul_eq_mul, mul_comm] using hidentity
  have hterm (index : SpatialIndex) : IntegrableOn
      (fun point => partialD index (fun other => source other index) point * test point)
        domain volume := (hpartialMem index).integrable_mul htest.memLp
  calc
    _ = ∑ index : SpatialIndex,
        -(∫ point in domain, partialD index (fun other => source other index) point * test point) :=
      Finset.sum_congr rfl (fun index _ => hparts index)
    _ = -(∑ index : SpatialIndex,
        ∫ point in domain, partialD index (fun other => source other index) point * test point) :=
      by simp only [Finset.sum_neg_distrib]
    _ = _ := by
      simp only [neg_mul, Finset.sum_mul]
      rw [integral_neg, integral_finsetSum _ (fun index _ => hterm index)]

theorem exists_weak_hessian_of_C1_linear_divergence
    (center : SpatialPoint) (radius innerRadius : ℝ)
    (hinner : 0 < innerRadius) (hradii : innerRadius < radius)
    (scalar : SpatialPoint → ℝ) (hscalar : ContDiffOn ℝ 1 scalar (ball center radius))
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (hvalue : (graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball center radius)] scalar)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (source : SpatialPoint → SpatialPoint)
    (hcoefficient : ∀ point ∈ closedBall center radius, ContDiffAt ℝ 1 coefficient point)
    (hsource : ∀ point ∈ closedBall center radius, ContDiffAt ℝ 1 source point)
    (hsymmetric : ∀ point ∈ closedBall center radius,
      (coefficient point : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hpositive : ∀ point ∈ closedBall center radius, ∀ vector : SpatialPoint, vector ≠ 0 →
      0 < inner ℝ (coefficient point vector) vector)
    (flux forcing : Lp SpatialPoint 2 (volume.restrict (ball center radius)))
    (hforcing : forcing =ᵐ[volume.restrict (ball center radius)] source)
    (hflux : flux =ᵐ[volume.restrict (ball center radius)] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point)
    (hweak : ∀ test : H01 (ball center radius),
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0) :
    ∃ hessian : SpatialIndex → SpatialIndex → L2D (ball center innerRadius),
      (∀ row, HasWeakGradOn (ball center innerRadius) (partialD row scalar)
        (fun direction => hessian row direction)) ∧
      (∀ row, MemLp (partialD row scalar) 2 (volume.restrict (ball center innerRadius))) ∧
      ∀ row direction, MemLp (hessian row direction : SpatialPoint → ℝ) 2
        (volume.restrict (ball center innerRadius)) := by
  classical
  let domain := ball center radius
  let compact := closedBall center radius
  have hradius : 0 < radius := hinner.trans hradii
  have hcompact : IsCompact compact := isCompact_closedBall center radius
  have hcontinuous : ContinuousOn coefficient compact :=
    fun point hpoint => (hcoefficient point hpoint).continuousAt.continuousWithinAt
  obtain ⟨ellipticity, hellipticity, helliptic⟩ :=
    Elliptic.exists_uniformlyElliptic_on_compact coefficient compact hcompact
      ⟨center, mem_closedBall_self hradius.le⟩ hcontinuous hsymmetric hpositive
  obtain ⟨rawBound, hbound⟩ := hcompact.exists_bound_of_continuousOn hcontinuous
  let coefficientBound := max rawBound 0
  have hcoefficientBound : 0 ≤ coefficientBound := le_max_right _ _
  have hnorm (point : SpatialPoint) (hpoint : point ∈ compact) :
      ‖coefficient point‖ ≤ coefficientBound := (hbound point hpoint).trans (le_max_left _ _)
  have hcoefficientOn : ContDiffOn ℝ 1 coefficient compact :=
    fun point hpoint => (hcoefficient point hpoint).contDiffWithinAt
  obtain ⟨spatialLip, hspatialLip⟩ := hcoefficientOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall center radius) hcompact
  let linearFlux := flux + forcing
  have hlinearFlux : linearFlux =ᵐ[volume.restrict domain] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) := by
    filter_upwards [Lp.coeFn_add flux forcing, hflux] with point hadd hpoint
    simp only [linearFlux, hadd, Pi.add_apply, hpoint, sub_add_cancel]
  let scalarSource := fun point =>
    -(∑ index : SpatialIndex, partialD index (fun other => source other index) point)
  have hsourcePartial (index : SpatialIndex) :
      ContinuousOn (partialD index (fun point => source point index)) compact := by
    intro point hpoint
    have hentry : ContDiffAt ℝ 1 (fun other => source other index) point :=
      (EuclideanSpace.proj (𝕜 := ℝ) index).contDiff.contDiffAt.comp point (hsource point hpoint)
    exact (hentry.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const |>.continuousWithinAt
  have hscalarSource : ContinuousOn scalarSource compact := by
    exact (continuousOn_finsetSum Finset.univ (fun index _ => hsourcePartial index)).neg
  have hscalarMem : MemLp scalarSource 2 (volume.restrict domain) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact isOpen_ball.measurableSet
      hcompact ball_subset_closedBall hscalarSource 2
  let scalarForcing : L2D domain := hscalarMem.toLp scalarSource
  let linearComponents := EllipticPdes.H1Graph.lpPiLpEquiv (volume.restrict domain) linearFlux
  have hlinearVector : vectorOfClasses linearComponents = linearFlux :=
    (EllipticPdes.H1Graph.lpPiLpEquiv (volume.restrict domain)).symm_apply_apply linearFlux
  have htests (test : SpatialPoint → ℝ) (htest : IsTestFn domain test) :
      (∑ index, ∫ point in domain, linearComponents index point * partialD index test point) =
        ∫ point in domain, scalarForcing point * test point := by
    have hcomponents := vectorOfClasses_ae linearComponents
    have hentries (index : SpatialIndex) :
        (linearComponents index : SpatialPoint → ℝ) =ᵐ[volume.restrict domain]
          fun point => linearFlux point index := by
      filter_upwards [hcomponents] with point hpoint
      rw [hlinearVector] at hpoint
      exact (congrArg (fun vector : SpatialPoint => vector index) hpoint).symm
    have hleft : (∑ index, ∫ point in domain,
        linearComponents index point * partialD index test point) =
        ∫ point in domain, inner ℝ (linearFlux point) (gradient test point) := by
      erw [← integral_finsetSum _ (fun index _ =>
        (Lp.memLp (linearComponents index)).integrable_mul (htest.memLp_partialD index))]
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr hentries] with point hpoint
      simp only [Pi.mul_apply,hpoint, PiLp.inner_apply, Real.inner_apply, gradient_coordinate_apply,
        partialD, partialDerivative, spatialDirection]
    have hparts := source_integration_by_parts center radius source hsource test htest
    have hsourceTerms (index : SpatialIndex) : IntegrableOn
        (fun point => source point index * partialD index test point) domain volume :=
      (((Lp.memLp forcing).ae_eq hforcing).eval_piLp index).integrable_mul (htest.memLp_partialD index)
    have hsourcePair : (∫ point in domain, inner ℝ (source point) (gradient test point)) =
        ∫ point in domain, scalarSource point * test point := by
      calc
        _ = ∫ point in domain, ∑ index : SpatialIndex,
            source point index * partialD index test point := by
          apply integral_congr_ae
          exact Eventually.of_forall fun point => by
            simp only [PiLp.inner_apply, Real.inner_apply, gradient_coordinate_apply,
              partialD, partialDerivative, spatialDirection]
        _ = ∑ index : SpatialIndex, ∫ point in domain,
            source point index * partialD index test point :=
          integral_finsetSum _ (fun index _ => hsourceTerms index)
        _ = _ := hparts
    have htestGradient := vectorOfClasses_ae (fun index => htest.testGraph index.succ)
    have hforcingTest : (∫ point in domain, inner ℝ (forcing point) (gradient test point)) =
        inner ℝ forcing (vectorOfClasses (fun index => htest.testGraph index.succ)) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [htestGradient, ae_all_iff.mpr (fun index => htest.coeFn_partialCls index)]
        with point hvector hpartial
      congr 1
      ext index
      rw [hvector]
      change gradient test point index = htest.partialCls index point
      rw [hpartial index]
      simpa only [partialD, partialDerivative, spatialDirection] using
        gradient_coordinate_apply test point index
    have htestZero := hweak ⟨htest.testGraph, testGraph_mem_H01 htest⟩
    rw [hleft]
    calc
      _ = inner ℝ linearFlux (vectorOfClasses (fun index => htest.testGraph index.succ)) := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [htestGradient, ae_all_iff.mpr (fun index => htest.coeFn_partialCls index)]
          with point hvector hpartial
        congr 1
        ext index
        rw [hvector]
        change gradient test point index = htest.partialCls index point
        rw [hpartial index]
        simpa only [partialD, partialDerivative, spatialDirection] using
          gradient_coordinate_apply test point index
      _ = inner ℝ forcing (vectorOfClasses (fun index => htest.testGraph index.succ)) := by
        change inner ℝ (flux + forcing) _ = _
        rw [inner_add_left, htestZero, zero_add]
      _ = ∫ point in domain, inner ℝ (source point) (gradient test point) := by
        rw [← hforcingTest]
        exact integral_congr_ae (hforcing.mono fun point hpoint => by dsimp only; rw [hpoint])
      _ = ∫ point in domain, scalarSource point * test point := hsourcePair
      _ = _ := integral_congr_ae (hscalarMem.coeFn_toLp.mono fun point hpoint => by dsimp only; rw [hpoint])
  have hequation (test : H01 domain) :
      (∫ point in domain, inner ℝ
        (coefficient point (vectorOfClasses (fun index => graph index.succ) point))
          (vectorOfClasses (fun index => (test : H1amb domain) index.succ) point)) =
        inner ℝ scalarForcing ((test : H1amb domain) 0) := by
    have h := flux_identity_on_H01_of_tests linearComponents scalarForcing htests test.property
    rw [← vectorOfClasses_inner, hlinearVector, L2.inner_def] at h
    refine (integral_congr_ae ?_).trans h
    exact hlinearFlux.mono fun point hpoint => by dsimp only; rw [hpoint]
  have hfluxMeasurable (current : H1amb domain) : AEStronglyMeasurable
      (fun point => coefficient point (vectorOfClasses (fun index => current index.succ) point))
        (volume.restrict domain) := by
    have happly : Continuous
        (fun pair : (SpatialPoint →L[ℝ] SpatialPoint) × SpatialPoint => pair.1 pair.2) :=
      continuous_fst.clm_apply continuous_snd
    exact happly.comp_aestronglyMeasurable
      (((hcontinuous.mono ball_subset_closedBall).aestronglyMeasurable isOpen_ball.measurableSet).prodMk
        (Lp.memLp (vectorOfClasses (fun index => current index.succ))).aestronglyMeasurable)
  have hsecond : ∀ region : Set SpatialPoint, IsCompact region → region ⊆ domain →
      ∀ direction index : SpatialIndex, ∃ derivative : L2D region,
        HasWeakDerivOn region direction
          (restrictL2 (Ω := region) (extendL2 isOpen_ball.measurableSet (graph index.succ))) derivative := by
    intro region hregion hinside
    apply exists_second_weak_derivatives_of_nonlinear_flux
      (graph := graph) (forcing := scalarForcing) center radius
      (fun point vector => coefficient point vector) ellipticity coefficientBound (spatialLip : ℝ)
      hellipticity hcoefficientBound spatialLip.coe_nonneg
      (fun point _ => map_zero (coefficient point))
    · intro point hpoint first second
      simpa only [map_sub] using helliptic.coercive point hpoint (first - second)
    · intro point hpoint first second
      rw [← map_sub]
      exact ((coefficient point).le_opNorm (first - second)).trans
        (mul_le_mul_of_nonneg_right (hnorm point hpoint) (norm_nonneg _))
    · intro first hfirst second hsecond vector
      calc
        _ = ‖(coefficient first - coefficient second) vector‖ := by rw [_root_.sub_apply]
        _ ≤ ‖coefficient first - coefficient second‖ * ‖vector‖ :=
          (coefficient first - coefficient second).le_opNorm vector
        _ ≤ ((spatialLip : ℝ) * ‖first - second‖) * ‖vector‖ :=
          mul_le_mul_of_nonneg_right
            (by simpa only [dist_eq_norm] using hspatialLip.dist_le_mul first hfirst second hsecond) (norm_nonneg _)
    · exact hfluxMeasurable
    · exact hgraph
    · exact hequation
    · exact hregion
    · exact hinside
  obtain ⟨hessian, hhessian⟩ :=
    exists_weak_hessian_on_inner_ball center radius innerRadius hinner hradii graph hsecond
  letI : IsFiniteMeasure (volume.restrict domain) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hpartial (row : SpatialIndex) : (graph row.succ : SpatialPoint → ℝ)
      =ᵐ[volume.restrict domain] partialD row scalar := by
    have hweakScalar := (EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hgraph).congr_ae
      hvalue (fun _ => EventuallyEq.rfl)
    have hclassical := hasWeakGradOn_of_coordinate_contDiffOn isOpen_ball hscalar
    have hpartialContinuous : ContinuousOn (partialD row scalar) domain :=
      (hscalar.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const
    exact HasWeakDerivAlong.ae_eq isOpen_ball
      (IntegrableOn.locallyIntegrableOn ((Lp.memLp (graph row.succ)).integrable (by norm_num)))
      (hpartialContinuous.locallyIntegrableOn isOpen_ball.measurableSet)
      ((hasWeakGradOn_iff.mp hweakScalar) row) ((hasWeakGradOn_iff.mp hclassical) row)
  have hsmall : ball center innerRadius ⊆ domain := ball_subset_ball hradii.le
  have hpartialSmall (row : SpatialIndex) : (graph row.succ : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball center innerRadius)] partialD row scalar :=
    ae_restrict_of_ae_restrict_of_subset hsmall (hpartial row)
  exact ⟨hessian,
    fun row => (hhessian row).congr_ae (hpartialSmall row) (fun _ => EventuallyEq.rfl),
    fun row => ((Lp.memLp (graph row.succ)).mono_measure
      (Measure.restrict_mono hsmall le_rfl)).ae_eq (hpartialSmall row),
    fun row direction => Lp.memLp (hessian row direction)⟩

end

end JSPPenrose.NonlinearEvans
