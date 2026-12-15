module

public import JSPPenrose.FiniteWeakJetBootstrap
public import JSPPenrose.JangFiniteJetFormulas
public import JSPPenrose.IntrinsicJangHessianHolder

/-!
The completed viscous Jang gradient equations supply the finite weak-jet
base for the same local scalar. The fixed smooth first-jet formulas then
give interior smoothness at the center by finite induction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology NNReal ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open NonlinearEvans FiniteJetCalculus

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance jangInteriorSmoothMeasurableSpace : MeasurableSpace M := borel M
local instance jangInteriorSmoothBorelSpace : BorelSpace M := ⟨rfl⟩

private theorem gradient_field_eq_of_completed_graph
    (center : SpatialPoint) (radius : ℝ)
    (scalar : SpatialPoint → ℝ) (hscalar : ContDiffOn ℝ 1 scalar (ball center radius))
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (hvalue : (graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball center radius)] scalar)
    (field : SpatialPoint → SpatialPoint) (hfield : ContinuousOn field (ball center radius))
    (hfieldAE : field =ᵐ[volume.restrict (ball center radius)]
      ManifoldMixedGraph.coordinateGradientMap (ball center radius) graph) :
    EqOn field (gradient scalar) (ball center radius) := by
  have hpartials := ManifoldMixedGraph.coordinate_partials_eq_of_mem_W12
    isOpen_ball graph hgraph scalar hscalar hvalue
  have hae : field =ᵐ[volume.restrict (ball center radius)] gradient scalar := by
    filter_upwards [hfieldAE, ManifoldMixedGraph.coordinateGradientMap_ae (ball center radius) graph,
      ae_all_iff.mpr hpartials] with point hfield hcoordinate hpartial
    rw [hfield, hcoordinate]
    ext index
    simp only [PiLp.toLp_apply]
    rw [hpartial index]
    simpa only [partialD, partialDerivative, spatialDirection] using
      (gradient_coordinate_apply scalar point index).symm
  have hgradient : ContinuousOn (gradient scalar) (ball center radius) := by
    change ContinuousOn
      (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ scalar point)) _
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (hscalar.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  exact Measure.eqOn_open_of_ae_eq hae isOpen_ball hfield hgradient

theorem contDiffAt_infty_of_completed_jang_gradient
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
    ContDiffAt ℝ ∞ scalar center := by
  classical
  obtain ⟨neighborhood, hopen, hcenter, hneighborhoodSubset, hC2,
      rowExponent, hrowExponent, hrowHolder⟩ :=
    chart.exists_hessian_holder_neighborhood_of_completed_jang_gradient data hcompact
      hinterior center hradius htarget hinside inverse hinverse hinverseEq measureBound
      hmeasureBound hdomination localGraph hgraph hvalue function viscosity parameter
      hviscosity hequation scalar hscalar hscalarAE gradientField constant exponent
      hexponent hexponentOne hgradient hgradientAE
  obtain ⟨graphRadius, hgraphRadius, hgraphOuter, _, derivativeGraph, hderivative,
      forcing, flux, hequations, _⟩ :=
    chart.exists_completed_jang_gradient_normalization data hcompact hinterior center
      hradius htarget hinside inverse hinverse hinverseEq measureBound hmeasureBound
      hdomination localGraph hgraph hvalue function viscosity parameter hviscosity
      hequation scalar hscalar hscalarAE gradientField constant exponent hexponent
      hexponentOne hgradient hgradientAE
  let region := neighborhood ∩ ball center graphRadius
  have hregion : IsOpen region := hopen.inter isOpen_ball
  have hcenterRegion : center ∈ region := ⟨hcenter, mem_ball_self hgraphRadius⟩
  have hrows : ∀ direction : SpatialIndex, ∃ rowConstant rowExponent : ℝ≥0, 0 < rowExponent ∧
      HolderOnWith rowConstant rowExponent (gradient (partialD direction scalar)) region := by
    intro direction
    obtain ⟨rowConstant, hrow⟩ := hrowHolder direction
    exact ⟨rowConstant, rowExponent, hrowExponent, hrow.mono inter_subset_left⟩
  obtain ⟨holderRadius, hholderRadius, hholderClosed, baseExponent,
      hbaseExponent, hbaseExponentOne, hbaseRows⟩ :=
    exists_common_holder_exponent_ball (fun direction => gradient (partialD direction scalar))
      region hregion center hcenterRegion hrows
  choose baseConstant hbaseHolder using hbaseRows
  let baseRadius := min (holderRadius / 2) (graphRadius / 2)
  have hbaseRadius : 0 < baseRadius := lt_min (half_pos hholderRadius) (half_pos hgraphRadius)
  have hbaseHolderRadius : baseRadius ≤ holderRadius :=
    (min_le_left _ _).trans (half_le_self hholderRadius.le)
  have hbaseGraph : baseRadius < graphRadius :=
    (min_le_right _ _).trans_lt (half_lt_self hgraphRadius)
  have hbaseRegion : closedBall center baseRadius ⊆ region :=
    (closedBall_subset_closedBall hbaseHolderRadius).trans hholderClosed
  have hbaseSubset : ball center baseRadius ⊆ ball center graphRadius :=
    ball_subset_ball hbaseGraph.le
  have hgraphSubset : ball center graphRadius ⊆ ball center radius :=
    ball_subset_ball hgraphOuter.le
  have hgraphClosed : closedBall center graphRadius ⊆ ball center radius :=
    closedBall_subset_ball hgraphOuter
  let principal := fun point => chart.jangCoordinatePrincipal data viscosity point (gradient scalar point)
  let sourceField := fun direction point =>
    chart.jangCoordinateLinearizedForcing data viscosity parameter scalar direction point (gradient scalar point)
  have hfield := gradient_field_eq_of_completed_graph center radius scalar hscalar
    (localGraph function) (hgraph function) hscalarAE.symm gradientField
    (hgradient.continuousOn hexponent) hgradientAE
  have hgradientContinuous : ContinuousOn (gradient scalar) (ball center radius) := by
    change ContinuousOn
      (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ scalar point)) _
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (hscalar.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have hprincipalContinuous : ContinuousOn principal (closedBall center graphRadius) := by
    intro point hp
    exact (chart.jangCoordinatePrincipal_contDiffAt data viscosity point (gradient scalar point)
      (htarget (ball_subset_closedBall (hgraphClosed hp)))).continuousAt.comp_continuousWithinAt
        (f := fun y => (y, gradient scalar y)) (continuousWithinAt_id.prodMk ((hgradientContinuous.mono hgraphClosed) point hp))
  obtain ⟨principalBound, hprincipalBound⟩ :=
    (isCompact_closedBall center graphRadius).exists_bound_of_continuousOn hprincipalContinuous
  have hnonnegative (point : SpatialPoint) (hp : point ∈ ball center graphRadius)
      (vector : SpatialPoint) : 0 * ‖vector‖ ^ 2 ≤ inner ℝ (principal point vector) vector := by
    obtain ⟨ellipticity, hellipticity, hcoercive⟩ :=
      chart.exists_jangCoordinatePrincipal_coercivity data viscosity hviscosity point (gradient scalar point)
        (htarget (ball_subset_closedBall (hgraphSubset hp)))
    exact (mul_le_mul_of_nonneg_right hellipticity.le (sq_nonneg ‖vector‖)).trans (hcoercive vector)
  have hpartials := ManifoldMixedGraph.coordinate_partials_eq_of_mem_W12 isOpen_ball
    (localGraph function) (hgraph function) scalar hscalar hscalarAE.symm
  have hbaseData (direction : SpatialIndex) :
      ∃ graph : H1amb (ball center baseRadius),
        ∃ source flux : Lp SpatialPoint 2 (volume.restrict (ball center baseRadius)),
          graph ∈ W12 (ball center baseRadius) ∧
          (graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball center baseRadius)] partialD direction scalar ∧
          source =ᵐ[volume.restrict (ball center baseRadius)] sourceField direction ∧
          flux =ᵐ[volume.restrict (ball center baseRadius)] (fun point =>
            principal point (vectorOfClasses (fun index => graph index.succ) point) - source point) ∧
          ∀ test : H01 (ball center baseRadius),
            inner ℝ flux (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0 := by
    have hforcingActual : forcing direction =ᵐ[volume.restrict (ball center graphRadius)] sourceField direction := by
      filter_upwards [(hequations direction).1, ae_restrict_mem isOpen_ball.measurableSet]
        with point hv hp
      rw [hfield (hgraphSubset hp)] at hv
      exact hv
    have hfluxActual : flux direction =ᵐ[volume.restrict (ball center graphRadius)] fun point =>
        principal point (vectorOfClasses (fun index => derivativeGraph direction index.succ) point) -
          forcing direction point := by
      filter_upwards [(hequations direction).2.1, ae_restrict_mem isOpen_ball.measurableSet]
        with point hv hp
      rw [hfield (hgraphSubset hp)] at hv
      exact hv
    obtain ⟨graph, flux, source, hgraph, hvalues, hforcingValue, _, _, hflux, hweak⟩ :=
      exists_restricted_elliptic_equation isOpen_ball.measurableSet isOpen_ball.measurableSet hbaseSubset
        (derivativeGraph direction) (hderivative direction).1 principal (flux direction) (forcing direction)
        0 principalBound
        ((ae_restrict_mem isOpen_ball.measurableSet).mono fun point hp => hnonnegative point hp)
        ((ae_restrict_mem isOpen_ball.measurableSet).mono fun point hp =>
          hprincipalBound point (ball_subset_closedBall hp)) hfluxActual (hequations direction).2.2
    refine ⟨graph, source, flux, hgraph, ?_, ?_, hflux, hweak⟩
    · exact (hvalues 0).trans (ae_restrict_of_ae_restrict_of_subset hbaseSubset
        ((hderivative direction).2.trans (ae_restrict_of_ae_restrict_of_subset hgraphSubset (hpartials direction))))
    · exact hforcingValue.trans (ae_restrict_of_ae_restrict_of_subset hbaseSubset hforcingActual)
  choose baseGraph baseSource baseFlux hbaseGraphMem hbaseValue hbaseSource hbaseFlux hbaseWeak using hbaseData
  apply contDiffAt_infty_of_first_partial_equations scalar (chart.jangJetPrincipal data viscosity)
    (chart.jangJetForcing data viscosity parameter) chart.chart.target chart.chart.open_target
    (chart.jangJetPrincipal_contDiffOn data viscosity) (chart.jangJetForcing_contDiffOn data viscosity parameter)
    _ _ center baseRadius hbaseRadius _ _ baseConstant baseExponent hbaseExponent hbaseExponentOne
    _ baseGraph hbaseGraphMem hbaseValue baseSource baseFlux _ _ hbaseWeak
  · intro point hp
    rw [chart.jangJetPrincipal_jetOf]
    exact chart.jangCoordinatePrincipal_isSymmetric data viscosity point (gradient scalar point) hp
  · intro point hp vector hvector
    rw [chart.jangJetPrincipal_jetOf]
    obtain ⟨ellipticity, hellipticity, hcoercive⟩ :=
      chart.exists_jangCoordinatePrincipal_coercivity data viscosity hviscosity point (gradient scalar point) hp
    exact (mul_pos hellipticity (pow_pos (norm_pos_iff.mpr hvector) 2)).trans_le (hcoercive vector)
  · intro point hp
    exact htarget (ball_subset_closedBall (hneighborhoodSubset (hbaseRegion hp).1))
  · intro point hp
    exact hC2.contDiffAt (hopen.mem_nhds (hbaseRegion hp).1)
  · intro direction
    exact (hbaseHolder direction).mono (closedBall_subset_closedBall hbaseHolderRadius)
  · intro direction
    rw [chart.jangJetForcing_comp_jetOf]
    exact hbaseSource direction
  · intro direction
    simpa only [chart.jangJetPrincipal_jetOf] using hbaseFlux direction

end

end JSPPenrose.SmoothCoordinateChart
