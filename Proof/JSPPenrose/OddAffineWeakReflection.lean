module
public import JSPPenrose.HalfSpaceWeakQuotient
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

public import JSPPenrose.OddAffineFlux
public import JSPPenrose.OddVectorWeakEquation
public import JSPPenrose.LocalW12Restriction

/-! An upper H01 graph and its original affine flux equation give a full-ball
weak equation, preserving the original odd value and gradient classes. -/

@[expose] public section

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section
set_option maxHeartbeats 1400000

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open NeumannReflection NonlinearEvans ViscousJangReflection

theorem exists_odd_affine_weak_extension
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (outerRadius radius : ℝ) (hradii : radius ≤ outerRadius)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : Measurable coefficient)
    (coefficientBound : ℝ) (hcoefficientBound : 0 ≤ coefficientBound)
    (hcoefficientNorm : ∀ point ∈ closedBall base radius, 0 ≤ point normal →
      ‖coefficient point‖ ≤ coefficientBound)
    (drift : SpatialPoint → SpatialPoint) (hdrift : Measurable drift)
    (driftBound : ℝ) (hdriftBound : 0 ≤ driftBound)
    (hdriftNorm : ∀ point ∈ ball base radius ∩ upperHalfSpace normal,
      ‖drift point‖ ≤ driftBound)
    (graph : H1amb (ball base outerRadius ∩ upperHalfSpace normal))
    (hgraph : graph ∈ H01 (ball base outerRadius ∩ upperHalfSpace normal))
    (forcing : L2D (ball base radius ∩ upperHalfSpace normal))
    (sourceBound : ℝ) (hsourceBound : 0 ≤ sourceBound)
    (hforcing : ∀ᵐ point ∂volume.restrict (ball base radius ∩ upperHalfSpace normal),
      |forcing point| ≤ sourceBound)
    (hequation : ∀ test : SpatialPoint → ℝ,
      IsTestFn (ball base radius ∩ upperHalfSpace normal) test →
        (∫ point in ball base radius ∩ upperHalfSpace normal,
          inner ℝ (coefficient point (vectorOfClasses (fun row => graph row.succ) point) +
            drift point) (gradient test point)) =
          ∫ point in ball base radius ∩ upperHalfSpace normal, forcing point * test point) :
    let outer := ball base outerRadius ∩ upperHalfSpace normal
    let upper := ball base radius ∩ upperHalfSpace normal
    let houter : MeasurableSet outer :=
      isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
    ∃ extension : H1amb (ball base radius), ∃ extendedForcing : L2D (ball base radius),
      extension ∈ W12 (ball base radius) ∧
      ((extension 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
        oddScalar normal (extendL2 houter (graph 0))) ∧
      (∀ row, (extension row.succ : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball base radius)]
          oddGradient normal (fun index => extendL2 houter (graph index.succ)) row) ∧
      (∀ᵐ point ∂volume.restrict (ball base radius), |extendedForcing point| ≤ sourceBound) ∧
      ∀ test : SpatialPoint → ℝ, IsTestFn (ball base radius) test →
        (∫ point in ball base radius,
          inner ℝ (reflectedCoefficient normal coefficient point
              (vectorOfClasses (fun row => extension row.succ) point) +
            oddVector normal (upper.indicator drift) point) (gradient test point)) =
          ∫ point in ball base radius, extendedForcing point * test point := by
  classical
  let outer := ball base outerRadius ∩ upperHalfSpace normal
  let upper := ball base radius ∩ upperHalfSpace normal
  let whole := ball base radius
  have houter : MeasurableSet outer :=
    isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  have hupper : MeasurableSet upper :=
    isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  have hsubset : upper ⊆ outer := inter_subset_inter_left _ (ball_subset_ball hradii)
  let localDrift := upper.indicator drift
  let originalFlux := fun point vector => coefficient point vector + localDrift point
  let derivative := fun (row : SpatialIndex) => (extendL2 houter (graph row.succ) : SpatialPoint → ℝ)
  let zeroDerivative := fun point => WithLp.toLp 2 (fun row => derivative row point)
  have hvectorLp : MemLp (vectorOfClasses (fun row => graph row.succ)) 2
      (volume.restrict upper) :=
    (Lp.memLp (vectorOfClasses (fun row => graph row.succ))).mono_measure
      (Measure.restrict_mono hsubset le_rfl)
  have hprincipalLp : MemLp
      (fun point => coefficient point (vectorOfClasses (fun row => graph row.succ) point))
      2 (volume.restrict upper) := by
    apply hvectorLp.of_le_mul (c := coefficientBound)
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hcoefficient.aestronglyMeasurable.prodMk hvectorLp.aestronglyMeasurable))
    filter_upwards [ae_restrict_mem hupper] with point hp
    exact ((coefficient point).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right
        (hcoefficientNorm point (ball_subset_closedBall hp.1) hp.2.le) (norm_nonneg _))
  letI : IsFiniteMeasure (volume.restrict whole) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  letI : IsFiniteMeasure (volume.restrict upper) :=
    isFiniteMeasure_of_le (volume.restrict whole)
      (Measure.restrict_mono inter_subset_left le_rfl)
  have hdriftLp : MemLp localDrift 2 (volume.restrict upper) := by
    apply MemLp.of_bound (hdrift.indicator hupper).aestronglyMeasurable driftBound
    filter_upwards [ae_restrict_mem hupper] with point hp
    simpa only [localDrift, indicator_of_mem hp] using hdriftNorm point hp
  have hfluxLp : MemLp
      (fun point => originalFlux point (vectorOfClasses (fun row => graph row.succ) point))
      2 (volume.restrict upper) := hprincipalLp.add hdriftLp
  let components := fun row => (hfluxLp.eval_piLp row).toLp
    (fun point => originalFlux point (vectorOfClasses (fun index => graph index.succ) point) row)
  have hcomponents (row : SpatialIndex) : (components row : SpatialPoint → ℝ)
      =ᵐ[volume.restrict upper] fun point =>
        originalFlux point (vectorOfClasses (fun index => graph index.succ) point) row :=
    (hfluxLp.eval_piLp row).coeFn_toLp
  have htests (test : SpatialPoint → ℝ) (htest : IsTestFn upper test) :
      (∑ row, ∫ point in upper, components row point * partialD row test point) =
        ∫ point in upper, forcing point * test point := by
    have hterm (row : SpatialIndex) : IntegrableOn
        (fun point => components row point * partialD row test point) upper volume :=
      (Lp.memLp (components row)).integrable_mul (htest.memLp_partialD row)
    calc
      _ = ∫ point in upper, ∑ row, components row point * partialD row test point :=
        (integral_finsetSum _ (fun row _ => hterm row)).symm
      _ = ∫ point in upper,
          inner ℝ (coefficient point (vectorOfClasses (fun row => graph row.succ) point) +
            drift point) (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr hcomponents, ae_restrict_mem hupper] with point hp hmember
        simp only [hp, originalFlux, localDrift, indicator_of_mem hmember,
          PiLp.inner_apply, Real.inner_apply, gradient_coordinate_apply,
          partialD, partialDerivative, spatialDirection]
      _ = _ := hequation test htest
  obtain ⟨wholeGraph, hwholeGraph, hwholeValue, hwholeDerivative⟩ :=
    oddExtension_mem_W12 houter hgraph normal
  let extension := localGraphRestriction MeasurableSet.univ whole wholeGraph
  have hextension : extension ∈ W12 whole :=
    localGraphRestriction_mem_W12 MeasurableSet.univ isOpen_ball.measurableSet
      (subset_univ _) wholeGraph hwholeGraph
  have hvalue : (extension 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict whole]
      oddScalar normal (extendL2 houter (graph 0)) :=
    (localGraphRestriction_ae MeasurableSet.univ isOpen_ball.measurableSet
      (subset_univ _) wholeGraph 0).trans (ae_restrict_of_ae hwholeValue)
  have hderivative (row : SpatialIndex) : (extension row.succ : SpatialPoint → ℝ)
      =ᵐ[volume.restrict whole] oddGradient normal derivative row :=
    (localGraphRestriction_ae MeasurableSet.univ isOpen_ball.measurableSet
      (subset_univ _) wholeGraph row.succ).trans (ae_restrict_of_ae (hwholeDerivative row))
  have hzeroFlux (row : SpatialIndex) :
      (extendL2 hupper (components row) : SpatialPoint → ℝ) =ᵐ[volume.restrict whole]
        fun point => originalFlux point (zeroDerivative point) row := by
    have hlocal := (ae_restrict_iff' hupper).mp (hcomponents row)
    have hvector := (ae_restrict_iff' houter).mp (vectorOfClasses_ae (fun index => graph index.succ))
    filter_upwards [ae_restrict_of_ae (coeFn_extendL2 hupper (components row)),
      ae_restrict_of_ae hlocal, ae_restrict_of_ae hvector,
      ae_restrict_of_ae (ae_all_iff.mpr (fun (index : SpatialIndex) => coeFn_extendL2 houter (graph index.succ))),
      ae_restrict_mem isOpen_ball.measurableSet] with point hflux hlocalPoint hvectorPoint hgradient hp
    by_cases hmember : point ∈ upper
    · have houterMember := hsubset hmember
      have hgradientValue : zeroDerivative point = vectorOfClasses (fun index => graph index.succ) point := by
        rw [hvectorPoint houterMember]
        ext index
        exact (hgradient index).trans (indicator_of_mem houterMember _)
      rw [hflux, indicator_of_mem hmember, hlocalPoint hmember, hgradientValue]
    · have hnotOuter : point ∉ outer := fun hmemberOuter => hmember ⟨hp, hmemberOuter.2⟩
      have hgradientZero : zeroDerivative point = (0 : SpatialPoint) := by
        ext index
        simp only [zeroDerivative, PiLp.toLp_apply, PiLp.zero_apply]
        exact (hgradient index).trans (indicator_of_notMem hnotOuter _)
      simp only [hflux, indicator_of_notMem hmember, originalFlux, hgradientZero,
        map_zero, localDrift, indicator_of_notMem hmember, add_zero, PiLp.zero_apply]
  have hreflectedComponents (row : SpatialIndex) :
      signedExtension normal (-reflectionSign normal row) (extendL2 hupper (components row))
        =ᵐ[volume.restrict whole] fun point =>
          (reflectedCoefficient normal coefficient point
            (vectorOfClasses (fun index => extension index.succ) point) +
              oddVector normal localDrift point) row := by
    have hflux := signedExtension_congr_ae_on_centered_ball normal base hbase radius
      (-reflectionSign normal row) (hzeroFlux row)
    filter_upwards [hflux,
      ae_restrict_of_ae (ae_all_iff.mpr (fun index =>
        oddGradient_zeroExtension_signed_ae houter normal (fun _ hp => hp.2) graph index)),
      ae_all_iff.mpr hderivative, vectorOfClasses_ae (fun index => extension index.succ)]
      with point hfluxPoint hoddPoint hderivativePoint hvectorPoint
    rw [hfluxPoint, hvectorPoint]
    have hvector : WithLp.toLp 2 (fun index => extension index.succ point) =
        oddVector normal zeroDerivative point := by
      rw [oddVector_eq_signed_components]
      congr 1
      funext index
      exact (hderivativePoint index).trans (hoddPoint index)
    rw [hvector]
    exact (oddVector_apply normal (fun other => originalFlux other (zeroDerivative other)) point row).symm.trans
      (congrArg (fun vector : SpatialPoint => vector row)
        (oddVector_linear_flux normal coefficient zeroDerivative localDrift point))
  let reflectedForcing := signedExtension normal (-1) (extendL2 hupper forcing)
  have hreflectedForcingLp : MemLp reflectedForcing 2 (volume.restrict whole) :=
    ((oddScalar_memLp normal (Lp.memLp (extendL2 hupper forcing))).ae_eq
      (oddScalar_zeroExtension_signed_ae hupper normal (fun _ hp => hp.2) forcing)).mono_measure
        Measure.restrict_le_self
  have hzeroBound : ∀ᵐ point ∂volume, |extendL2 hupper forcing point| ≤ sourceBound := by
    have hlocal := (ae_restrict_iff' hupper).mp hforcing
    filter_upwards [coeFn_extendL2 hupper forcing, hlocal] with point hextended hbound
    by_cases hp : point ∈ upper
    · rw [hextended, indicator_of_mem hp]
      exact hbound hp
    · simpa only [hextended, indicator_of_notMem hp, abs_zero] using hsourceBound
  have hreflectedBound : ∀ᵐ point ∂volume, |reflectedForcing point| ≤ sourceBound := by
    filter_upwards [hzeroBound,
      (reflection normal).measurePreserving.quasiMeasurePreserving.ae hzeroBound]
      with point hp hr
    by_cases hnormal : 0 ≤ point normal
    · simpa only [reflectedForcing, signedExtension_of_nonneg normal (-1) _ hnormal] using hp
    · simpa only [reflectedForcing, signedExtension_of_neg normal (-1) _ (lt_of_not_ge hnormal),
        neg_one_mul, abs_neg] using hr
  refine ⟨extension, hreflectedForcingLp.toLp reflectedForcing, hextension, hvalue,
    hderivative, ?_, ?_⟩
  · filter_upwards [hreflectedForcingLp.coeFn_toLp, ae_restrict_of_ae hreflectedBound] with point heq hbound
    rwa [heq]
  · intro test htest
    have hweak := odd_vector_weak_equation_of_local_L2_tests normal base hbase radius
      components forcing htests test htest
    have hleft : (∫ point in whole,
        inner ℝ (reflectedCoefficient normal coefficient point
          (vectorOfClasses (fun row => extension row.succ) point) + oddVector normal localDrift point)
          (gradient test point)) =
        ∫ point in whole, inner ℝ
          (WithLp.toLp 2 (fun row => signedExtension normal (-reflectionSign normal row)
            (extendL2 hupper (components row)) point)) (gradient test point) := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr hreflectedComponents] with point hp
      congr 1
      ext row
      exact (hp row).symm
    refine hleft.trans (hweak.trans ?_)
    apply integral_congr_ae
    filter_upwards [hreflectedForcingLp.coeFn_toLp] with point hp
    rw [hp]
    rfl

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
