import JSPPenrose.LinearChartEquation
import JSPPenrose.OddAffineWeakReflection
import JSPPenrose.ReflectedViscousCoefficients

/-! Odd extension of a local linear Dirichlet equation with its signed source identified exactly. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open ManifoldMixedGraph.ArtificialDirichlet NeumannReflection ViscousJangReflection
open EllipticPdes.Embedding

theorem reflect_L2_linear_equation
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (outerRadius radius : ℝ) (hradii : radius ≤ outerRadius)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : AEStronglyMeasurable coefficient (volume.restrict (ball base radius ∩ upperHalfSpace normal)))
    (coefficientBound : ℝ)
    (hcoefficientNorm : ∀ point ∈ ball base radius ∩ upperHalfSpace normal,
      ‖coefficient point‖ ≤ coefficientBound)
    (graph : H1amb (ball base outerRadius ∩ upperHalfSpace normal))
    (hgraph : graph ∈ H01 (ball base outerRadius ∩ upperHalfSpace normal))
    (forcing : L2D (ball base radius ∩ upperHalfSpace normal))
    (hequation : ∀ test : SpatialPoint → ℝ,
      IsTestFn (ball base radius ∩ upperHalfSpace normal) test →
        (∫ point in ball base radius ∩ upperHalfSpace normal,
          inner ℝ (coefficient point (vectorOfClasses (fun row => graph row.succ) point)) (gradient test point)) =
          ∫ point in ball base radius ∩ upperHalfSpace normal, forcing point * test point) :
    let outer := ball base outerRadius ∩ upperHalfSpace normal
    let upper := ball base radius ∩ upperHalfSpace normal
    let houter : MeasurableSet outer :=
      isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
    let hupper : MeasurableSet upper :=
      isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
    ∃ extension : H1amb (ball base radius),
      extension ∈ W12 (ball base radius) ∧
      ((extension 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
        oddScalar normal (extendL2 houter (graph 0))) ∧
      (∀ row, (extension row.succ : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball base radius)]
          oddGradient normal (fun index => extendL2 houter (graph index.succ)) row) ∧
      ∀ test : SpatialPoint → ℝ, IsTestFn (ball base radius) test →
        (∫ point in ball base radius,
          inner ℝ (reflectedCoefficient normal coefficient point
              (vectorOfClasses (fun row => extension row.succ) point)) (gradient test point)) =
          ∫ point in ball base radius,
            signedExtension normal (-1) (extendL2 hupper forcing) point * test point := by
  classical
  let outer := ball base outerRadius ∩ upperHalfSpace normal
  let upper := ball base radius ∩ upperHalfSpace normal
  let whole := ball base radius
  have houter : MeasurableSet outer :=
    isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  have hupper : MeasurableSet upper :=
    isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  have hsubset : upper ⊆ outer := inter_subset_inter_left _ (ball_subset_ball hradii)
  let localDrift := fun _ : SpatialPoint => (0 : SpatialPoint)
  let originalFlux := coefficient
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
        (hcoefficient.prodMk hvectorLp.aestronglyMeasurable))
    filter_upwards [ae_restrict_mem hupper] with point hp
    exact ((coefficient point).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right
        (hcoefficientNorm point hp) (norm_nonneg _))
  have hfluxLp := hprincipalLp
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
          inner ℝ (coefficient point (vectorOfClasses (fun row => graph row.succ) point)) (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr hcomponents] with point hp
        simp only [hp, originalFlux,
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
        simp only [zeroDerivative, PiLp.zero_apply]
        exact (hgradient index).trans (indicator_of_notMem hnotOuter _)
      simp only [hflux, indicator_of_notMem hmember, originalFlux, hgradientZero,
        map_zero, PiLp.zero_apply]
  have hreflectedComponents (row : SpatialIndex) :
      signedExtension normal (-reflectionSign normal row) (extendL2 hupper (components row))
        =ᵐ[volume.restrict whole] fun point =>
          (reflectedCoefficient normal coefficient point
            (vectorOfClasses (fun index => extension index.succ) point)) row := by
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
    have line : oddVector normal (fun y => originalFlux y (zeroDerivative y)) point =
        reflectedCoefficient normal coefficient point (oddVector normal zeroDerivative point) := by
      have z : oddVector normal localDrift point = 0 := by
        simp [localDrift,oddVector]
      simpa only [localDrift,add_zero,originalFlux,z] using
        oddVector_linear_flux normal coefficient zeroDerivative localDrift point
    exact (oddVector_apply normal (fun other => originalFlux other (zeroDerivative other)) point row).symm.trans
      (congrArg (fun vector : SpatialPoint => vector row) line)
  refine ⟨extension,hextension,hvalue,hderivative,?_⟩
  · intro test htest
    have hweak := odd_vector_weak_equation_of_local_L2_tests normal base hbase radius
      components forcing htests test htest
    have hleft : (∫ point in whole,
        inner ℝ (reflectedCoefficient normal coefficient point
          (vectorOfClasses (fun row => extension row.succ) point))
          (gradient test point)) =
        ∫ point in whole, inner ℝ
          (WithLp.toLp 2 (fun row => signedExtension normal (-reflectionSign normal row)
            (extendL2 hupper (components row)) point)) (gradient test point) := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr hreflectedComponents] with point hp
      congr 1
      ext row
      exact (hp row).symm
    exact hleft.trans hweak

end JSPPenrose.CompactFlatHessian
