module

public import JSPPenrose.IntrinsicJangLinearizedHolder
public import JSPPenrose.IntrinsicViscousJangLocal
public import JSPPenrose.CoordinateWeakHessian
public import JSPPenrose.LocalL2FluxEquation

/-!
Each coordinate derivative of the same completed viscous Jang solution has
an actual W12 graph on a smaller ball. Its L2 flux satisfies the H01 weak
equation with the principal coefficient and forcing already identified
from that solution and its Holder gradient representative.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise NNReal ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding NonlinearEvans
open WeakRegularizedSource

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance jangGradientGraphMeasurableSpace : MeasurableSpace M := borel M
local instance jangGradientGraphBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_completed_jang_gradient_graphs
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {domain : Set M} (hcompact : IsCompact (closure domain))
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (htarget : closedBall center radius ⊆ chart.chart.target)
    (hinside : chart.chart.symm '' ball center radius ⊆ domain)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (ball center radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (ball center radius)) ≤ measureBound • data.volume)
    (localGraph : ManifoldMixedGraph.IntrinsicH1 data domain hcompact →L[ℝ] H1amb (ball center radius))
    (hgraph : ∀ function, localGraph function ∈ W12 (ball center radius))
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball center radius)]
        (ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm)
    (function : ManifoldMixedGraph.IntrinsicH1 data domain hcompact)
    (viscosity parameter : ℝ) (hviscosity : 0 < viscosity)
    (hequation : ∀ test : ManifoldMixedGraph.IntrinsicH1 data domain hcompact,
      ManifoldMixedGraph.IntrinsicH1.jangFluxFunctional data hcompact function test +
          viscosity * ManifoldMixedGraph.IntrinsicH1.dirichletForm data hcompact function test +
          parameter * inner ℝ (ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact function)
            (ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact test) =
        -inner ℝ (ManifoldMixedGraph.IntrinsicH1.jangTensorSource data hcompact function)
          (ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact test))
    (scalar : SpatialPoint → ℝ) (hscalar : ContDiffOn ℝ 1 scalar (ball center radius))
    (hscalarAE : scalar =ᵐ[volume.restrict (ball center radius)] localGraph function 0)
    (gradientField : SpatialPoint → SpatialPoint) (constant exponent : ℝ≥0)
    (hexponent : 0 < exponent) (hexponentOne : exponent ≤ 1)
    (hgradient : HolderOnWith constant exponent gradientField (ball center radius))
    (hgradientAE : gradientField =ᵐ[volume.restrict (ball center radius)]
      ManifoldMixedGraph.coordinateGradientMap (ball center radius) (localGraph function)) :
    ∃ innerRadius > (0 : ℝ), innerRadius < radius ∧ ∃ bound ≥ (0 : ℝ),
      ∃ derivativeGraph : SpatialIndex → H1amb (ball center innerRadius),
      (∀ direction, derivativeGraph direction ∈ W12 (ball center innerRadius) ∧
        (derivativeGraph direction 0 : SpatialPoint → ℝ)
          =ᵐ[volume.restrict (ball center innerRadius)] localGraph function direction.succ) ∧
      ∃ forcing flux : SpatialIndex → Lp SpatialPoint 2 (volume.restrict (ball center innerRadius)),
        (∀ direction,
          (forcing direction : SpatialPoint → SpatialPoint) =ᵐ[volume.restrict (ball center innerRadius)]
            (fun point => chart.jangCoordinateLinearizedForcing data viscosity parameter scalar
              direction point (gradientField point)) ∧
          (forcing direction : SpatialPoint → SpatialPoint) =ᵐ[volume.restrict (ball center innerRadius)]
            (fun point => -(chart.jangCoordinateSpatialFlux data viscosity direction point
              (ManifoldMixedGraph.coordinateGradientMap (ball center radius) (localGraph function) point) +
              (chart.volumeDensity data point *
                (-ManifoldMixedGraph.IntrinsicH1.jangTensorSource data hcompact function (chart.chart.symm point) -
                  parameter * ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact function (chart.chart.symm point))) •
                  EuclideanSpace.single direction 1)) ∧
          (flux direction : SpatialPoint → SpatialPoint) =ᵐ[volume.restrict (ball center innerRadius)]
            (fun point => chart.jangCoordinatePrincipal data viscosity point (gradientField point)
              (vectorOfClasses (fun index => derivativeGraph direction index.succ) point) - forcing direction point) ∧
          ∀ test : H01 (ball center innerRadius),
            inner ℝ (flux direction) (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0) ∧
        ∀ first ∈ ball center innerRadius, ∀ second ∈ ball center innerRadius,
          ‖chart.jangCoordinatePrincipal data viscosity first (gradientField first) -
              chart.jangCoordinatePrincipal data viscosity second (gradientField second)‖ ≤
                bound * dist first second ^ (exponent : ℝ) ∧
          ∀ direction, ‖chart.jangCoordinateLinearizedForcing data viscosity parameter scalar
              direction first (gradientField first) -
            chart.jangCoordinateLinearizedForcing data viscosity parameter scalar
              direction second (gradientField second)‖ ≤ bound * dist first second ^ (exponent : ℝ) := by
  classical
  let graph := localGraph function
  let vector : SpatialPoint → SpatialPoint := fun point => WithLp.toLp 2 (fun index => graph index.succ point)
  obtain ⟨source, hsourceAE, hlocal⟩ :=
    ManifoldMixedGraph.IntrinsicH1.exists_local_viscous_jang_equation data hcompact chart hinterior
      center radius hradius htarget hinside inverse hinverse hinverseEq measureBound hmeasureBound
      hdomination localGraph hgraph hvalue viscosity parameter function hequation
  obtain ⟨holderRadius, hholderRadius, hholderOuter, holderBound, hholderBound,
      _, hforcingOriginal, hholder⟩ := chart.exists_completed_jang_linearized_holder_fields data hcompact center hradius
    (ball_subset_closedBall.trans htarget) hinside inverse hinverse hinverseEq measureBound hmeasureBound
    hdomination localGraph hgraph hvalue function viscosity parameter scalar hscalar hscalarAE
    gradientField constant exponent hexponent hexponentOne hgradient hgradientAE
  let innerRadius := min holderRadius radius / 2
  have hinnerRadius : 0 < innerRadius := div_pos (lt_min hholderRadius hradius) (by norm_num)
  have hinnerHolder : innerRadius < holderRadius :=
    (half_lt_self (lt_min hholderRadius hradius)).trans_le (min_le_left _ _)
  have hinnerOuter : innerRadius < radius :=
    (half_lt_self (lt_min hholderRadius hradius)).trans_le (min_le_right _ _)
  let region : Opens SpatialPoint := ⟨ball center innerRadius, isOpen_ball⟩
  let compact := closedBall center innerRadius
  let density := chart.volumeDensity data
  let coefficient : TensorField := fun point => (chart.metricInCoordinates data point)⁻¹
  let sourceField := fun point => density point *
    (-chart.jangCoordinateTensorSource data point (gradientField point) - parameter * scalar point)
  let principal := fun point => chart.jangCoordinatePrincipal data viscosity point (gradientField point)
  let forcingField := fun direction point => -(chart.jangCoordinateSpatialFlux data viscosity direction
    point (gradientField point) + sourceField point • EuclideanSpace.single direction 1)
  have hcompactLocal : IsCompact compact := isCompact_closedBall _ _
  have hsmallOuter : (region : Set SpatialPoint) ⊆ ball center radius := ball_subset_ball hinnerOuter.le
  have hcompactOuter : compact ⊆ ball center radius := closedBall_subset_ball hinnerOuter
  have hcompactTarget : compact ⊆ chart.chart.target :=
    hcompactOuter.trans (ball_subset_closedBall.trans htarget)
  let : IsFiniteMeasure (volume.restrict (ball center innerRadius)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hrawAE : ManifoldMixedGraph.coordinateGradientMap (ball center radius) graph
      =ᵐ[volume.restrict (ball center radius)] vector := ManifoldMixedGraph.coordinateGradientMap_ae _ _
  have hgradientRaw := Filter.EventuallyEq.trans hgradientAE hrawAE
  have hsourceIdentity := chart.jangTensorSource_coordinate_ae data hcompact center radius
    (ball_subset_closedBall.trans htarget) hinside inverse hinverse hinverseEq measureBound hmeasureBound
    hdomination localGraph hgraph hvalue function
  have hvalueIdentity := Filter.EventuallyEq.trans hscalarAE (hvalue function)
  have hsourceField : sourceField =ᵐ[volume.restrict region] (source : SpatialPoint → ℝ) := by
    apply ae_restrict_of_ae_restrict_of_subset hsmallOuter
    filter_upwards [hsourceAE, hsourceIdentity, hvalueIdentity, hgradientAE]
      with point hs hi hv hg
    have hv' : scalar point =
        ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact function (chart.chart.symm point) := hv
    dsimp only [sourceField, density]
    rw [hg, ← hi, hv']
    exact hs.symm
  have hlocalVector (test : SpatialPoint → ℝ) (htest : IsTestFn (ball center radius) test) :
      (∫ point in ball center radius, inner ℝ (chart.jangCoordinateFlux data viscosity point
        (vector point)) (gradient test point)) = ∫ point in ball center radius, source point * test point := by
    refine (integral_congr_ae ?_).trans (hlocal test htest)
    filter_upwards [hrawAE] with point hp
    rw [hp]
  have hgradientContinuous := (hgradient.continuousOn hexponent).mono hcompactOuter
  have hdensitySmooth : ∀ point ∈ compact, ContDiffAt ℝ ∞ density point :=
    fun point hpoint => chart.volumeDensity_contDiffAt data (hcompactTarget hpoint)
  have hcoefficientSmooth : ∀ point ∈ compact, ContDiffAt ℝ ∞ coefficient point := by
    intro point hpoint
    exact contDiffAt_tensor_inverse (chart.metricInCoordinates_contDiffAt data (hcompactTarget hpoint))
      (chart.metricInCoordinates_posDef data (hcompactTarget hpoint)).det_pos.ne'
  have hentrySmooth (row column : SpatialIndex) (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffAt ℝ ∞ (fun other => coefficient other row column) point :=
    (tensorEntryMap row column).contDiff.contDiffAt.comp point (hcoefficientSmooth point hp)
  have hdensityWeak : EllipticPdes.HasWeakFDerivOn region density (fderiv ℝ density) volume :=
    EllipticPdes.hasWeakFDerivOn_fderiv (fun point hp =>
      ((hdensitySmooth point (ball_subset_closedBall hp)).of_le (by simp)).contDiffWithinAt)
  have hcoefficientWeak (row column : SpatialIndex) : EllipticPdes.HasWeakFDerivOn region
      (fun point => coefficient point row column) (fderiv ℝ (fun point => coefficient point row column)) volume :=
    EllipticPdes.hasWeakFDerivOn_fderiv (fun point hp =>
      ((hentrySmooth row column point (ball_subset_closedBall hp)).of_le (by simp)).contDiffWithinAt)
  have hdensityL2 : MemLp (fderiv ℝ density) 2 (volume.restrict region) :=
    memLp_of_continuousOn_compact isOpen_ball.measurableSet hcompactLocal ball_subset_closedBall
      (fun point hp => ((hdensitySmooth point hp).continuousAt_fderiv (by simp)).continuousWithinAt) 2
  have hcoefficientL2 (row column : SpatialIndex) :
      MemLp (fderiv ℝ (fun point => coefficient point row column)) 2 (volume.restrict region) :=
    memLp_of_continuousOn_compact isOpen_ball.measurableSet hcompactLocal ball_subset_closedBall
      (fun point hp => ((hentrySmooth row column point hp).continuousAt_fderiv (by simp)).continuousWithinAt) 2
  obtain ⟨hessian, hhessian⟩ := chart.exists_jang_weak_hessian_on_inner_ball data center radius
    innerRadius hinnerRadius hinnerOuter htarget viscosity hviscosity graph (hgraph function) source (by
      intro test htest
      refine (integral_congr_ae ?_).trans (hlocalVector test htest)
      filter_upwards [vectorOfClasses_ae (fun index => graph index.succ)] with x hx
      rw [hx])
  let second (row : SpatialIndex) := gradCLM (fun direction => (hessian row direction : SpatialPoint → ℝ))
  have hsecondL2 (row : SpatialIndex) : MemLp (second row) 2 (volume.restrict region) :=
    (memLp_gradCLM_of_forall (by norm_num) (fun direction => Lp.memLp (hessian row direction))).1
  have hvalueL2 (index : Fin 4) : MemLp (graph index) 2 (volume.restrict region) :=
    (Lp.memLp (graph index)).mono_measure (Measure.restrict_mono hsmallOuter le_rfl)
  have hfirst : EllipticPdes.HasWeakFDerivOn region (graph 0)
      (gradCLM (fun index => (graph index.succ : SpatialPoint → ℝ))) volume :=
    (hasWeakGradOn_iff_hasWeakFDerivOn isOpen_ball
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((hvalueL2 0).locallyIntegrable (by norm_num)))
      (fun index => (locallyIntegrableOn_of_locallyIntegrable_restrict ((hvalueL2 index.succ).locallyIntegrable (by norm_num))))).mp
        ((EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 (hgraph function)).mono hsmallOuter)
  have hsecond (row : SpatialIndex) : EllipticPdes.HasWeakFDerivOn region
      (fun point => vector point row) (second row) volume := by
    have h := (hasWeakGradOn_iff_hasWeakFDerivOn isOpen_ball
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((hvalueL2 row.succ).locallyIntegrable (by norm_num)))
      (fun direction => (locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp (hessian row direction)).locallyIntegrable (by norm_num))))).mp
        (hhessian row)
    simpa only [vector, PiLp.toLp_apply] using! h
  obtain ⟨densityBound, hdensityBound⟩ := hcompactLocal.exists_bound_of_continuousOn
    (fun point hp => (hdensitySmooth point hp).continuousAt.continuousWithinAt)
  obtain ⟨coefficientBound, hcoefficientBound⟩ := hcompactLocal.exists_bound_of_continuousOn
    (fun point hp => (hcoefficientSmooth point hp).continuousAt.continuousWithinAt)
  obtain ⟨gradientBound, hgradientBound⟩ := hcompactLocal.exists_bound_of_continuousOn hgradientContinuous
  let bound := max 1 (max densityBound (max coefficientBound gradientBound))
  have hbound : 1 ≤ bound := le_max_left _ _
  have hdensityBoundFinal : ∀ᵐ point ∂volume.restrict region, |density point| ≤ bound := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hp
    exact (show |density point| ≤ densityBound by
      simpa only [Real.norm_eq_abs] using hdensityBound point (ball_subset_closedBall hp)).trans
        ((le_max_left densityBound _).trans (le_max_right _ _))
  have hcoefficientBoundFinal (row column : SpatialIndex) :
      ∀ᵐ point ∂volume.restrict region, |coefficient point row column| ≤ bound := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hp
    have he := Matrix.norm_apply_le_norm (coefficient point) (i := row) (j := column)
    exact (show |coefficient point row column| ≤ ‖coefficient point‖ by simpa only [Real.norm_eq_abs] using he).trans
      ((hcoefficientBound point (ball_subset_closedBall hp)).trans
        ((le_max_left coefficientBound gradientBound).trans
          ((le_max_right densityBound _).trans (le_max_right _ _))))
  have hgradientBoundFinal (row : SpatialIndex) :
      ∀ᵐ point ∂volume.restrict region, |vector point row| ≤ bound := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hsmallOuter hgradientRaw] with point hp hg
    rw [← hg]
    exact (show |gradientField point row| ≤ ‖gradientField point‖ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (gradientField point) row).trans
      ((hgradientBound point (ball_subset_closedBall hp)).trans
        ((le_max_right coefficientBound gradientBound).trans
          ((le_max_right densityBound _).trans (le_max_right _ _))))
  have hsymmetric : ∀ᵐ point ∂volume.restrict region, (Elliptic.matrixCLM (coefficient point)).IsSymmetric := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hp
    exact coordinatePrincipal_symmetric (chart.metricInCoordinates_posDef data (hcompactTarget (ball_subset_closedBall hp)))
  have hpositive : ∀ᵐ point ∂volume.restrict region,
      0 ≤ inner ℝ (Elliptic.matrixCLM (coefficient point) (vector point)) (vector point) := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hp
    by_cases hz : vector point = 0
    · simp only [hz, map_zero, inner_zero_left, le_refl]
    · exact (coordinatePrincipal_positive
        (chart.metricInCoordinates_posDef data (hcompactTarget (ball_subset_closedBall hp))) (vector point) hz).le
  have hsourceLocal : LocallyIntegrableOn source region volume :=
    (locallyIntegrableOn_of_locallyIntegrable_restrict (((Lp.memLp source).mono_measure (Measure.restrict_mono hsmallOuter le_rfl)).locallyIntegrable (by norm_num)))
  have hweak (test : SpatialPoint → ℝ) (htest : ContDiff ℝ (⊤ : ℕ∞) test)
      (hcompactTest : HasCompactSupport test) (hsupport : tsupport test ⊆ region) :
      (∫ point, inner ℝ (Jang.weightedViscousCoefficientFlux (density point)
        (Elliptic.matrixCLM (coefficient point)) viscosity (vector point)) (gradient test point)) =
          ∫ point, source point * test point := by
    have ht : IsTestFn (ball center radius) test := ⟨htest, hcompactTest, hsupport.trans hsmallOuter⟩
    have hgzero (point : SpatialPoint) (hp : point ∉ ball center radius) : gradient test point = 0 := by
      have hd : fderiv ℝ test point = 0 := fderiv_of_notMem_tsupport ℝ (fun h => hp (ht.tsupport_subset h))
      simp only [gradient, hd, map_zero]
    calc
      _ = ∫ point in ball center radius, inner ℝ (chart.jangCoordinateFlux data viscosity point
          (vector point)) (gradient test point) := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro point hp
        rw [hgzero point hp, inner_zero_right]
      _ = ∫ point in ball center radius, source point * test point := hlocalVector test ht
      _ = ∫ point, source point * test point := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro point hp
        rw [image_eq_zero_of_notMem_tsupport (fun h => hp (ht.tsupport_subset h)), mul_zero]
  have hweakSum (test : SpatialPoint → ℝ) (htest : ContDiff ℝ (⊤ : ℕ∞) test)
      (hcompactTest : HasCompactSupport test) (hsupport : tsupport test ⊆ region) :
      (∑ row, ∫ point, (Jang.weightedViscousCoefficientFlux (density point)
        (Elliptic.matrixCLM (coefficient point)) viscosity (vector point)) row * partialD row test point) =
          ∫ point, source point * test point := by
    have hflux := Jang.bounded_coordinate_flux_hasWeakFDerivOn region density coefficient vector
      (fderiv ℝ density) (fun row column => fderiv ℝ (fun point => coefficient point row column))
      second hdensityWeak hcoefficientWeak hsecond hdensityL2 hcoefficientL2 hsecondL2 bound hbound
      hdensityBoundFinal hcoefficientBoundFinal hgradientBoundFinal hpositive viscosity
    have hterm (row : SpatialIndex) : Integrable (fun point =>
        (Jang.weightedViscousCoefficientFlux (density point) (Elliptic.matrixCLM (coefficient point))
          viscosity (vector point)) row * partialD row test point) := by
      have h := ((hflux row).1 0).locallyIntegrableOn_fun.integrable_smul_of_tsupport_subset
        (htest.continuous_partialD (by simp) row) (hcompactTest.partialD row)
        ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single row 1)).trans hsupport)
      simpa only [partialD, smul_eq_mul, mul_comm] using h
    rw [← integral_finsetSum _ (fun row _ => hterm row)]
    have hi (point : SpatialPoint) :
        (∑ row, (Jang.weightedViscousCoefficientFlux (density point)
          (Elliptic.matrixCLM (coefficient point)) viscosity (vector point)) row * partialD row test point) =
        inner ℝ (Jang.weightedViscousCoefficientFlux (density point)
          (Elliptic.matrixCLM (coefficient point)) viscosity (vector point)) (gradient test point) := by
      simp only [PiLp.inner_apply, Real.inner_apply]
      apply Finset.sum_congr rfl
      intro row _
      rw [gradient_coordinate_apply]
      rfl
    rw [show (fun point => ∑ row, (Jang.weightedViscousCoefficientFlux (density point)
      (Elliptic.matrixCLM (coefficient point)) viscosity (vector point)) row * partialD row test point) =
      (fun point => inner ℝ (Jang.weightedViscousCoefficientFlux (density point)
        (Elliptic.matrixCLM (coefficient point)) viscosity (vector point)) (gradient test point)) from funext hi]
    exact hweak test htest hcompactTest hsupport
  let derivativeGraph (direction : SpatialIndex) : H1amb (region : Set SpatialPoint) :=
    WithLp.toLp 2 (Fin.cons ((hvalueL2 direction.succ).toLp (graph direction.succ))
      (fun index => (Lp.memLp (hessian direction index)).toLp (hessian direction index)))
  have hderivativeGraph (direction : SpatialIndex) : derivativeGraph direction ∈ W12 (region : Set SpatialPoint) :=
    EllipticPdes.Extension.mem_W12_of_hasWeakGradOn (hvalueL2 direction.succ)
      (fun index => Lp.memLp (hessian direction index)) (hhessian direction)
  have hderivativeValue (direction : SpatialIndex) : (derivativeGraph direction 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict region] graph direction.succ := (hvalueL2 direction.succ).coeFn_toLp
  have hderivativeGradient (direction : SpatialIndex) :
      vectorOfClasses (fun index => derivativeGraph direction index.succ)
        =ᵐ[volume.restrict region] fun point => WithLp.toLp 2 (fun index => hessian direction index point) := by
    filter_upwards [vectorOfClasses_ae (fun index => derivativeGraph direction index.succ),
      ae_all_iff.mpr (fun index => (Lp.memLp (hessian direction index)).coeFn_toLp)] with point hv hh
    rw [hv]
    ext index
    simpa only [derivativeGraph, PiLp.toLp_apply, Fin.cons_succ] using hh index
  have hprincipalContinuous : ContinuousOn principal compact := fun point hp =>
    (chart.jangCoordinatePrincipal_contDiffAt data viscosity point (gradientField point)
      (hcompactTarget hp)).continuousAt.comp_continuousWithinAt (f:=fun y => (y,gradientField y))
        (continuousWithinAt_id.prodMk (hgradientContinuous point hp))
  have hsourceContinuous : ContinuousOn sourceField compact := by
    have htensor : ContinuousOn (fun point => chart.jangCoordinateTensorSource data point (gradientField point)) compact :=
      fun point hp => (chart.jangCoordinateTensorSource_contDiffAt data point (gradientField point)
        (hcompactTarget hp)).continuousAt.comp_continuousWithinAt (f:=fun y => (y,gradientField y))
          (continuousWithinAt_id.prodMk (hgradientContinuous point hp))
    have hd : ContinuousOn density compact :=
      fun point hp => (hdensitySmooth point hp).continuousAt.continuousWithinAt
    exact hd.mul (htensor.neg.sub (continuousOn_const.mul (hscalar.continuousOn.mono hcompactOuter)))
  have hforcingContinuous (direction : SpatialIndex) : ContinuousOn (forcingField direction) compact := by
    have hs : ContinuousOn (fun point => chart.jangCoordinateSpatialFlux data viscosity direction
        point (gradientField point)) compact := fun point hp =>
      (chart.jangCoordinateSpatialFlux_contDiffAt data viscosity direction point (gradientField point)
        (hcompactTarget hp)).continuousAt.comp_continuousWithinAt (f:=fun y => (y,gradientField y))
          (continuousWithinAt_id.prodMk (hgradientContinuous point hp))
    exact (hs.add (hsourceContinuous.smul continuousOn_const)).neg
  have hforcingMem (direction : SpatialIndex) : MemLp (forcingField direction) 2 (volume.restrict region) :=
    memLp_of_continuousOn_compact isOpen_ball.measurableSet hcompactLocal ball_subset_closedBall
      (hforcingContinuous direction) 2
  let forcing (direction : SpatialIndex) := (hforcingMem direction).toLp (forcingField direction)
  have hforcing (direction : SpatialIndex) : (forcing direction : SpatialPoint → SpatialPoint)
      =ᵐ[volume.restrict region] forcingField direction := (hforcingMem direction).coeFn_toLp
  obtain ⟨principalBound, hprincipalBound⟩ := hcompactLocal.exists_bound_of_continuousOn hprincipalContinuous
  have hprincipalMeasurable : AEStronglyMeasurable principal (volume.restrict region) :=
    (hprincipalContinuous.mono ball_subset_closedBall).aestronglyMeasurable isOpen_ball.measurableSet
  have hproduct (direction : SpatialIndex) : MemLp (fun point => principal point
      (vectorOfClasses (fun index => derivativeGraph direction index.succ) point)) 2 (volume.restrict region) := by
    have happly : Continuous
        (fun pair : (SpatialPoint →L[ℝ] SpatialPoint) × SpatialPoint => pair.1 pair.2) :=
      continuous_fst.clm_apply continuous_snd
    apply (Lp.memLp (vectorOfClasses (fun index => derivativeGraph direction index.succ))).of_le_mul
      (c := principalBound) (happly.comp_aestronglyMeasurable (hprincipalMeasurable.prodMk
        (Lp.memLp (vectorOfClasses (fun index => derivativeGraph direction index.succ))).aestronglyMeasurable))
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hp
    exact ((principal point).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hprincipalBound point (ball_subset_closedBall hp)) (norm_nonneg _))
  let flux (direction : SpatialIndex) := ((hproduct direction).sub (Lp.memLp (forcing direction))).toLp
    (fun point => principal point (vectorOfClasses (fun index => derivativeGraph direction index.succ) point) - forcing direction point)
  have hflux (direction : SpatialIndex) : (flux direction : SpatialPoint → SpatialPoint) =ᵐ[volume.restrict region]
      (fun point => principal point (vectorOfClasses (fun index => derivativeGraph direction index.succ) point) - forcing direction point) :=
    MemLp.coeFn_toLp _
  refine ⟨innerRadius, hinnerRadius, hinnerOuter, holderBound, hholderBound, derivativeGraph,
    fun direction => ⟨hderivativeGraph direction, hderivativeValue direction⟩, forcing, flux,
    ?_, fun first hf other ho => hholder first (ball_subset_ball hinnerHolder.le hf)
      other (ball_subset_ball hinnerHolder.le ho)⟩
  intro direction
  refine ⟨hforcing direction,
    Filter.EventuallyEq.trans (hforcing direction)
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hinnerHolder.le) (hforcingOriginal direction)),
    hflux direction, ?_⟩
  apply vector_flux_equation_of_test_functions (flux direction)
  intro test htest
  have hdifferentiated := Jang.weak_viscous_gradient_equation region density coefficient
    (graph 0) (fun index => (graph index.succ : SpatialPoint → ℝ)) (fderiv ℝ density)
    (fun row column => fderiv ℝ (fun point => coefficient point row column)) second
    hdensityWeak hcoefficientWeak hfirst hsecond hdensityL2 hcoefficientL2 hsecondL2 bound hbound
    hdensityBoundFinal hcoefficientBoundFinal hgradientBoundFinal hsymmetric hpositive
    viscosity source hsourceLocal hweakSum direction test htest.1 htest.2.1 htest.2.2
  refine (integral_congr_ae ?_).trans hdifferentiated
  filter_upwards [hflux direction, hforcing direction, hderivativeGradient direction,
    ae_restrict_of_ae_restrict_of_subset hsmallOuter hgradientRaw, hsourceField]
      with point hj hf hv hp hs
  rw [hj, hf, hv]
  change inner ℝ (chart.jangCoordinatePrincipal data viscosity point (gradientField point)
      (WithLp.toLp 2 (fun index => hessian direction index point)) -
      (-(chart.jangCoordinateSpatialFlux data viscosity direction point (gradientField point) +
        sourceField point • EuclideanSpace.single direction 1))) (gradient test point) = _
  simpa only [hp, hs, sub_neg_eq_add, jangCoordinatePrincipal, jangCoordinateSpatialFlux,
    density, coefficient, vector, second, gradCLM_apply_single, add_assoc]

end

end JSPPenrose.SmoothCoordinateChart
