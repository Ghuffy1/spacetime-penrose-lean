module

public import JSPPenrose.CoordinateWeakSourceH1
public import JSPPenrose.WeakFluxDifferentiation
public import JSPPenrose.WeakHessianSymmetry
public import JSPPenrose.IntrinsicH1CoordinatePartials
public import JSPPenrose.LocalEllipticRestriction

/-!
The weak derivative of a linear divergence equation retains its original
scalar and Hessian. The differentiated forcing is the actual source
derivative minus the coefficient derivative applied to the gradient.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ContDiff Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open WeakRegularizedSource

def linearDifferentiatedForcing
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (source : SpatialPoint → SpatialPoint) (scalar : SpatialPoint → ℝ)
    (direction : SpatialIndex) (point : SpatialPoint) : SpatialPoint :=
  fderiv ℝ source point (spatialDirection direction) -
    (fderiv ℝ coefficient point (spatialDirection direction)) (gradient scalar point)

theorem exists_differentiated_linear_flux
    (center : SpatialPoint) (radius : ℝ)
    (scalar : SpatialPoint → ℝ)
    (hscalar : ∀ point ∈ closedBall center radius, ContDiffAt ℝ 1 scalar point)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (hvalue : (graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball center radius)] scalar)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (source : SpatialPoint → SpatialPoint)
    (hcoefficient : ∀ point ∈ closedBall center radius, ContDiffAt ℝ 1 coefficient point)
    (hsource : ∀ point ∈ closedBall center radius, ContDiffAt ℝ 1 source point)
    (hessian : SpatialIndex → SpatialIndex → L2D (ball center radius))
    (hhessian : ∀ row, HasWeakGradOn (ball center radius) (partialD row scalar)
      (fun column => hessian row column))
    (flux : Lp SpatialPoint 2 (volume.restrict (ball center radius)))
    (hflux : flux =ᵐ[volume.restrict (ball center radius)] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - source point)
    (hweak : ∀ test : H01 (ball center radius),
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0) :
    ∃ derivativeGraph : SpatialIndex → H1amb (ball center radius),
      (∀ direction, derivativeGraph direction ∈ W12 (ball center radius) ∧
        (derivativeGraph direction 0 : SpatialPoint → ℝ)
          =ᵐ[volume.restrict (ball center radius)] partialD direction scalar) ∧
      ∃ forcing derivativeFlux : SpatialIndex → Lp SpatialPoint 2 (volume.restrict (ball center radius)),
        ∀ direction,
          (forcing direction : SpatialPoint → SpatialPoint)
            =ᵐ[volume.restrict (ball center radius)]
              linearDifferentiatedForcing coefficient source scalar direction ∧
          (derivativeFlux direction : SpatialPoint → SpatialPoint)
            =ᵐ[volume.restrict (ball center radius)] (fun point =>
              coefficient point (vectorOfClasses (fun index => derivativeGraph direction index.succ) point) -
                forcing direction point) ∧
          ∀ test : H01 (ball center radius),
            inner ℝ (derivativeFlux direction)
              (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0 := by
  classical
  let region : Opens SpatialPoint := ⟨ball center radius, isOpen_ball⟩
  let compact := closedBall center radius
  let first := fun index => partialD index scalar
  let second := fun index => gradCLM (fun column => (hessian index column : SpatialPoint → ℝ))
  let entry := fun row column point => coefficient point (spatialDirection column) row
  let sourceEntry := fun row point => source point row
  let rowFunction := fun row point =>
    (∑ column, entry row column point * first column point) - sourceEntry row point
  let derivative := fun row point => (∑ column,
    (entry row column point • second column point + first column point • fderiv ℝ (entry row column) point)) -
      fderiv ℝ (sourceEntry row) point
  let rawFlux := fun point => coefficient point (gradient scalar point) - source point
  have hcompact : IsCompact compact := isCompact_closedBall center radius
  let : IsFiniteMeasure (volume.restrict (ball center radius)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hscalarOn : ContDiffOn ℝ 1 scalar (region : Set SpatialPoint) :=
    fun point hp => (hscalar point (ball_subset_closedBall hp)).contDiffWithinAt
  have hfirstContinuous (index : SpatialIndex) : ContinuousOn (first index) compact :=
    fun point hp => ((hscalar point hp).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const |>.continuousWithinAt
  have hfirstMem (index : SpatialIndex) : MemLp (first index) 2 (volume.restrict region) :=
    memLp_of_continuousOn_compact isOpen_ball.measurableSet hcompact ball_subset_closedBall
      (hfirstContinuous index) 2
  have hfirstWeak : EllipticPdes.HasWeakFDerivOn region scalar (gradCLM first) volume :=
    (hasWeakGradOn_iff_hasWeakFDerivOn isOpen_ball
      (hscalarOn.continuousOn.locallyIntegrableOn isOpen_ball.measurableSet)
      (fun index => ((hfirstContinuous index).mono ball_subset_closedBall).locallyIntegrableOn
        isOpen_ball.measurableSet)).mp (hasWeakGradOn_of_coordinate_contDiffOn isOpen_ball hscalarOn)
  have hsecondWeak (index : SpatialIndex) :
      EllipticPdes.HasWeakFDerivOn region (first index) (second index) volume :=
    (hasWeakGradOn_iff_hasWeakFDerivOn isOpen_ball
      ((hfirstContinuous index).mono ball_subset_closedBall |>.locallyIntegrableOn isOpen_ball.measurableSet)
      (fun column => locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp (hessian index column)).locallyIntegrable (by norm_num)))).mp (hhessian index)
  have hentryAt (row column : SpatialIndex) (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffAt ℝ 1 (entry row column) point :=
    (EuclideanSpace.proj (𝕜 := ℝ) row).contDiff.contDiffAt.comp point
      ((hcoefficient point hp).clm_apply contDiffAt_const)
  have hsourceAt (row : SpatialIndex) (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffAt ℝ 1 (sourceEntry row) point :=
    (EuclideanSpace.proj (𝕜 := ℝ) row).contDiff.contDiffAt.comp point (hsource point hp)
  have hsmoothWeak (value : SpatialPoint → ℝ)
      (hregular : ∀ point ∈ compact, ContDiffAt ℝ 1 value point) :
      EllipticPdes.HasWeakFDerivOn region value (fderiv ℝ value) volume :=
    EllipticPdes.hasWeakFDerivOn_fderiv
      (fun point hp => (hregular point (ball_subset_closedBall hp)).contDiffWithinAt)
  have hbounded (value : SpatialPoint → ℝ) (hcontinuous : ContinuousOn value compact) :
      ∃ bound : ℝ, ∀ᵐ point ∂volume.restrict region, |value point| ≤ bound := by
    obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn hcontinuous
    exact ⟨bound, (ae_restrict_mem isOpen_ball.measurableSet).mono fun point hp =>
      by simpa only [Real.norm_eq_abs] using hbound point (ball_subset_closedBall hp)⟩
  have hproductWeak (row column : SpatialIndex) : EllipticPdes.HasWeakFDerivOn region
      (fun point => entry row column point * first column point)
      (fun point => entry row column point • second column point +
        first column point • fderiv ℝ (entry row column) point) volume := by
    obtain ⟨entryBound, hentryBound⟩ := hbounded (entry row column)
      (fun point hp => (hentryAt row column point hp).continuousAt.continuousWithinAt)
    obtain ⟨firstBound, hfirstBound⟩ := hbounded (first column) (hfirstContinuous column)
    exact weak_mul_of_bounded (hsmoothWeak _ (hentryAt row column)) (hsecondWeak column)
      hentryBound hfirstBound
  have hrowWeak (row : SpatialIndex) :
      EllipticPdes.HasWeakFDerivOn region (rowFunction row) (derivative row) volume := by
    have h := (EllipticPdes.HasWeakFDerivOn.sum Finset.univ
      (fun column _ => hproductWeak row column)).sub (hsmoothWeak _ (hsourceAt row))
    refine h.congr_ae (Eventually.of_forall ?_) (Eventually.of_forall ?_)
    · intro point
      simp only [rowFunction, Finset.sum_apply, Pi.sub_apply]
    · intro point
      simp only [derivative, Finset.sum_apply, Pi.sub_apply]
  have hgradientExpansion (point : SpatialPoint) :
      gradient scalar point = ∑ column, first column point • spatialDirection column := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, first,
      gradient_coordinate_apply, partialD, partialDerivative, spatialDirection] using
        ((EuclideanSpace.basisFun SpatialIndex ℝ).sum_repr (gradient scalar point)).symm
  have hrowValue (row : SpatialIndex) (point : SpatialPoint) :
      rowFunction row point = rawFlux point row := by
    symm
    change ((EuclideanSpace.proj (𝕜 := ℝ) row).comp (coefficient point)) (gradient scalar point) -
      sourceEntry row point = _
    rw [hgradientExpansion]
    simp only [rowFunction, entry, map_sum, map_smul, ContinuousLinearMap.comp_apply,
      EuclideanSpace.coe_proj, smul_eq_mul, mul_comm]
  have hgradientAE : vectorOfClasses (fun index => graph index.succ)
      =ᵐ[volume.restrict region] gradient scalar := by
    filter_upwards [vectorOfClasses_ae (fun index => graph index.succ), ae_all_iff.mpr
      (ManifoldMixedGraph.coordinate_partials_eq_of_mem_W12 isOpen_ball graph hgraph scalar hscalarOn hvalue)]
        with point hv hp
    rw [hv]
    ext index
    exact (hp index).trans (gradient_coordinate_apply scalar point index).symm
  have hrawAE : flux =ᵐ[volume.restrict region] rawFlux := by
    filter_upwards [hflux, hgradientAE] with point hf hg
    simpa only [rawFlux, hg] using hf
  have hrawEquation (test : SpatialPoint → ℝ) (htest : IsTestFn region test) :
      (∫ point, inner ℝ (rawFlux point) (gradient test point)) = 0 := by
    calc
      _ = ∫ point in region, inner ℝ (rawFlux point) (gradient test point) := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro point hp
        have hz := fderiv_of_notMem_tsupport ℝ (fun h => hp (htest.tsupport_subset h))
        simp only [gradient, hz, map_zero, inner_zero_right]
      _ = ∫ point in region, inner ℝ (flux point) (gradient test point) := by
        apply integral_congr_ae
        exact hrawAE.mono fun point hp => by dsimp only;rw [hp]
      _ = 0 := vector_flux_test_identity flux hweak test htest
  have hweakRows (test : SpatialPoint → ℝ) (htest : ContDiff ℝ (⊤ : ℕ∞) test)
      (hcompactTest : HasCompactSupport test) (hsupport : tsupport test ⊆ region) :
      (∑ row, ∫ point, rowFunction row point * partialD row test point) =
        ∫ point, (0 : ℝ) * test point := by
    have hterm (row : SpatialIndex) : Integrable
        (fun point => rowFunction row point * partialD row test point) := by
      obtain ⟨hr, hc, hs⟩ := isTest_partialD htest hcompactTest hsupport row
      simpa only [smul_eq_mul, mul_comm] using
        (hrowWeak row 0).locallyIntegrableOn_fun.integrable_smul_of_tsupport_subset hr.continuous hc hs
    rw [← integral_finsetSum _ (fun row _ => hterm row)]
    have hp (point : SpatialPoint) :
        (∑ row, rowFunction row point * partialD row test point) =
          inner ℝ (rawFlux point) (gradient test point) := by
      simp only [hrowValue, PiLp.inner_apply, Real.inner_apply, gradient_coordinate_apply,
        partialD, partialDerivative, spatialDirection]
    simpa only [hp, zero_mul, integral_zero] using hrawEquation test ⟨htest, hcompactTest, hsupport⟩
  have hsymmetry (direction : SpatialIndex) : ∀ᵐ point ∂volume.restrict region, ∀ column,
      hessian column direction point = hessian direction column point := by
    exact ae_all_iff.mpr fun column => by
      simpa only [first, second, gradCLM_apply_single] using!
        weak_hessian_symmetry region scalar first second hfirstWeak hsecondWeak column direction
  have hentryDerivative (row column : SpatialIndex) (point : SpatialPoint) (hp : point ∈ compact)
      (direction : SpatialIndex) :
      fderiv ℝ (entry row column) point (spatialDirection direction) =
        (fderiv ℝ coefficient point (spatialDirection direction)) (spatialDirection column) row := by
    let evaluation : (SpatialPoint →L[ℝ] SpatialPoint) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) row).comp (ContinuousLinearMap.apply ℝ SpatialPoint (spatialDirection column))
    have h := (evaluation.hasFDerivAt.comp point
      ((hcoefficient point hp).differentiableAt one_ne_zero).hasFDerivAt).fderiv
    have hv := congrArg (fun linear => linear (spatialDirection direction)) h
    simpa only [evaluation, entry, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, EuclideanSpace.coe_proj] using! hv
  have hsourceDerivative (row : SpatialIndex) (point : SpatialPoint) (hp : point ∈ compact)
      (direction : SpatialIndex) :
      fderiv ℝ (sourceEntry row) point (spatialDirection direction) =
        fderiv ℝ source point (spatialDirection direction) row := by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) row).hasFDerivAt.comp point
      ((hsource point hp).differentiableAt one_ne_zero).hasFDerivAt).fderiv
    simpa only [sourceEntry, Function.comp_apply, ContinuousLinearMap.comp_apply,
      EuclideanSpace.coe_proj] using! congrArg (fun linear => linear (spatialDirection direction)) h
  let derivativeGraph (direction : SpatialIndex) : H1amb (region : Set SpatialPoint) :=
    WithLp.toLp 2 (Fin.cons ((hfirstMem direction).toLp (first direction))
      (fun index => (Lp.memLp (hessian direction index)).toLp (hessian direction index)))
  have hderivativeGraph (direction : SpatialIndex) : derivativeGraph direction ∈ W12 (region : Set SpatialPoint) :=
    EllipticPdes.Extension.mem_W12_of_hasWeakGradOn (hfirstMem direction)
      (fun index => Lp.memLp (hessian direction index)) (hhessian direction)
  have hderivativeValue (direction : SpatialIndex) :
      (derivativeGraph direction 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region] first direction :=
    (hfirstMem direction).coeFn_toLp
  have hderivativeGradient (direction : SpatialIndex) : vectorOfClasses
      (fun index => derivativeGraph direction index.succ) =ᵐ[volume.restrict region]
        fun point => WithLp.toLp 2 (fun index => hessian direction index point) := by
    filter_upwards [vectorOfClasses_ae (fun index => derivativeGraph direction index.succ),
      ae_all_iff.mpr (fun index => (Lp.memLp (hessian direction index)).coeFn_toLp)] with point hv hh
    rw [hv]
    ext index
    simpa only [derivativeGraph, PiLp.toLp_apply, Fin.cons_succ] using hh index
  have hgradientContinuous : ContinuousOn (gradient scalar) compact := by
    intro point hp
    exact ((InnerProductSpace.toDual ℝ SpatialPoint).symm.toContinuousLinearEquiv.continuous.continuousAt.comp
      ((hscalar point hp).continuousAt_fderiv one_ne_zero)).continuousWithinAt
  have hforcingContinuous (direction : SpatialIndex) :
      ContinuousOn (linearDifferentiatedForcing coefficient source scalar direction) compact := by
    have hP : ContinuousOn (fun point => fderiv ℝ coefficient point (spatialDirection direction)) compact :=
      fun point hp => ((hcoefficient point hp).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const |>.continuousWithinAt
    have hF : ContinuousOn (fun point => fderiv ℝ source point (spatialDirection direction)) compact :=
      fun point hp => ((hsource point hp).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const |>.continuousWithinAt
    exact hF.sub (hP.clm_apply hgradientContinuous)
  have hforcingMem (direction : SpatialIndex) : MemLp
      (linearDifferentiatedForcing coefficient source scalar direction) 2 (volume.restrict region) :=
    memLp_of_continuousOn_compact isOpen_ball.measurableSet hcompact ball_subset_closedBall
      (hforcingContinuous direction) 2
  let forcing (direction : SpatialIndex) :=
    (hforcingMem direction).toLp (linearDifferentiatedForcing coefficient source scalar direction)
  have hforcing (direction : SpatialIndex) : (forcing direction : SpatialPoint → SpatialPoint)
      =ᵐ[volume.restrict region] linearDifferentiatedForcing coefficient source scalar direction :=
    (hforcingMem direction).coeFn_toLp
  obtain ⟨coefficientBound, hbound⟩ := hcompact.exists_bound_of_continuousOn
    (fun point hp => (hcoefficient point hp).continuousAt.continuousWithinAt)
  have hcoefficientMeasurable : AEStronglyMeasurable coefficient (volume.restrict region) :=
    ((show ContinuousOn coefficient compact from fun point hp =>
      (hcoefficient point hp).continuousAt.continuousWithinAt).mono ball_subset_closedBall).aestronglyMeasurable
        isOpen_ball.measurableSet
  have hproduct (direction : SpatialIndex) : MemLp (fun point => coefficient point
      (vectorOfClasses (fun index => derivativeGraph direction index.succ) point)) 2 (volume.restrict region) := by
    have happly : Continuous
        (fun pair : (SpatialPoint →L[ℝ] SpatialPoint) × SpatialPoint => pair.1 pair.2) :=
      continuous_fst.clm_apply continuous_snd
    apply (Lp.memLp (vectorOfClasses (fun index => derivativeGraph direction index.succ))).of_le_mul
      (c := coefficientBound) (happly.comp_aestronglyMeasurable (hcoefficientMeasurable.prodMk
        (Lp.memLp (vectorOfClasses (fun index => derivativeGraph direction index.succ))).aestronglyMeasurable))
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hp
    exact ((coefficient point).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hbound point (ball_subset_closedBall hp)) (norm_nonneg _))
  let derivativeFlux (direction : SpatialIndex) :=
    ((hproduct direction).sub (Lp.memLp (forcing direction))).toLp
      (fun point => coefficient point (vectorOfClasses (fun index => derivativeGraph direction index.succ) point) -
        forcing direction point)
  have hderivativeFlux (direction : SpatialIndex) :
      (derivativeFlux direction : SpatialPoint → SpatialPoint) =ᵐ[volume.restrict region]
        fun point => coefficient point (vectorOfClasses (fun index => derivativeGraph direction index.succ) point) -
          forcing direction point := MemLp.coeFn_toLp _
  refine ⟨derivativeGraph, fun direction => ⟨hderivativeGraph direction, hderivativeValue direction⟩,
    forcing, derivativeFlux, ?_⟩
  intro direction
  refine ⟨hforcing direction, hderivativeFlux direction, ?_⟩
  apply vector_flux_equation_of_test_functions (derivativeFlux direction)
  intro test htest
  have hdifferentiated := differentiated_weak_flux_vector_equation region rowFunction derivative hrowWeak
    (fun _ => 0) (continuousOn_const.locallyIntegrableOn isOpen_ball.measurableSet)
    hweakRows direction test htest.1 htest.2.1 htest.2.2
  have hsplit : (fun point => WithLp.toLp 2 (fun row => derivative row point (spatialDirection direction)))
      =ᵐ[volume.restrict region] fun point => coefficient point
        (WithLp.toLp 2 (fun column => hessian direction column point)) -
          linearDifferentiatedForcing coefficient source scalar direction point := by
    filter_upwards [hsymmetry direction, ae_restrict_mem isOpen_ball.measurableSet] with point hs hp
    have hprincipal : coefficient point (WithLp.toLp 2 (fun column => hessian direction column point)) =
        ∑ column, hessian direction column point • coefficient point (spatialDirection column) := by
      rw [show (WithLp.toLp 2 (fun column => hessian direction column point) : SpatialPoint) =
        ∑ column, hessian direction column point • spatialDirection column from by
          simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
            PiLp.toLp_apply, spatialDirection] using
            ((EuclideanSpace.basisFun SpatialIndex ℝ).sum_repr
              (WithLp.toLp 2 (fun column => hessian direction column point))).symm]
      simp only [map_sum, map_smul]
    have hspatial : (fderiv ℝ coefficient point (spatialDirection direction)) (gradient scalar point) =
        ∑ column, first column point •
          (fderiv ℝ coefficient point (spatialDirection direction)) (spatialDirection column) := by
      rw [hgradientExpansion, map_sum]
      exact Finset.sum_congr rfl fun column _ => map_smul _ _ _
    ext row
    have hprincipalRow :
        coefficient point (WithLp.toLp 2 (fun column => hessian direction column point)) row =
          ∑ column, hessian direction column point * entry row column point := by
      have h := congrArg (EuclideanSpace.proj (𝕜 := ℝ) row) hprincipal
      rw [map_sum] at h
      simpa only [map_smul, EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul, entry] using h
    have hspatialRow :
        (fderiv ℝ coefficient point (spatialDirection direction)) (gradient scalar point) row =
          ∑ column, first column point *
            (fderiv ℝ coefficient point (spatialDirection direction)) (spatialDirection column) row := by
      have h := congrArg (EuclideanSpace.proj (𝕜 := ℝ) row) hspatial
      rw [map_sum] at h
      simpa only [map_smul, EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul] using h
    have hentryD (column : SpatialIndex) :=
      hentryDerivative row column point (ball_subset_closedBall hp) direction
    have hsourceD := hsourceDerivative row point (ball_subset_closedBall hp) direction
    have hsecondD (column : SpatialIndex) :
        second column point (spatialDirection direction) = hessian column direction point :=
      gradCLM_apply_single _ _ _
    simp only [derivative, hsecondD, _root_.sub_apply,
      _root_.add_apply, sum_apply, _root_.smul_apply, smul_eq_mul,
      hentryD, hsourceD, hs, linearDifferentiatedForcing, hprincipalRow, hspatialRow,
      PiLp.toLp_apply, PiLp.sub_apply, Finset.sum_add_distrib, mul_comm]
    ring
  have hwhole : (∫ point, inner ℝ
      (WithLp.toLp 2 (fun row => derivative row point (spatialDirection direction)) : SpatialPoint)
      (gradient test point)) = 0 := by
    simpa only [zero_smul, add_zero] using! hdifferentiated
  calc
    _ = ∫ point in region, inner ℝ
        (WithLp.toLp 2 (fun row => derivative row point (spatialDirection direction)) : SpatialPoint)
        (gradient test point) := by
      apply integral_congr_ae
      filter_upwards [hderivativeFlux direction, hforcing direction,
        hderivativeGradient direction, hsplit] with point hj hf hg hs
      rw [hj, hf, hg, hs]
    _ = ∫ point, inner ℝ
        (WithLp.toLp 2 (fun row => derivative row point (spatialDirection direction)) : SpatialPoint)
        (gradient test point) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro point hp
      have hz := fderiv_of_notMem_tsupport ℝ (fun h => hp (htest.tsupport_subset h))
      simp only [gradient, hz, map_zero, inner_zero_right]
    _ = 0 := hwhole

end

end JSPPenrose.NonlinearEvans
