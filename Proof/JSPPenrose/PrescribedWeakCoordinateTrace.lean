module

public import JSPPenrose.IntrinsicProfileWithinWeakCoordinates
public import JSPPenrose.ChartSecondFundamentalFormRegularity
public import JSPPenrose.LocalProfileWeakTrace
public import JSPPenrose.LocalW12Restriction
public import JSPPenrose.CoordinateRepresentativeAE
public import JSPPenrose.LocalHessianDerivativeLimit

/-! The geometric weak equation on the prescribed region holds pointwise in the interior chart for a C² representative. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold Topology ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev CoupledWarp NonlinearEvans

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicProfileSmoothMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicProfileSmoothBorelSpace : BorelSpace M := ⟨rfl⟩

theorem prescribed_weak_classical_coordinate_neighborhood
    (data : SmoothInitialData M) {domain : Set M} (hopen : IsOpen domain)
    (hcompact : IsCompact (closure domain))
    (D : Set M) (unique : UniqueMDiffOn (𝓡∂ 3) D) (inside : closure domain ⊆ D)
    (openInside : domain ⊆ interior D) (function : IntrinsicH1 data domain hcompact)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ)
    (hprescribed : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ prescribed)
    (viscosity capillarity : ℝ)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      profileFluxFunctional data hcompact scale hscale prescribed hprescribed.continuous function test +
        viscosity * dirichletForm data hcompact function test +
        capillarity * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
          inner ℝ (profileSourceWithin data hcompact D unique inside scale hscale prescribed
            ((hprescribed.of_le (by simp)).contMDiffOn) function)
            (valueMap data hcompact test))
    (representative : M → ℝ)
    (hC2 : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 representative (domain ∩ (𝓡∂ 3).interior M))
    (hvalue : representative =ᵐ[data.volume.restrict domain] valueMap data hcompact function)
    (center : M) (hcenter : center ∈ domain ∩ (𝓡∂ 3).interior M) :
    let chart := interiorSmoothCoordinateChart center
    let base := chart.metricInCoordinates data
    let tensor := chart.tensorInCoordinates data
    let scalar := representative ∘ chart.chart.symm
    let prescribedCoordinate := prescribed ∘ chart.chart.symm
    let height := fun point => profileHeight scale hscale
      (prescribedCoordinate point, positiveMatrixFrame ((base point)⁻¹) (gradient scalar point))
    ∃ radius > (0 : ℝ), closedBall (chart.chart center) radius ⊆ chart.chart.target ∧
      chart.chart.symm '' ball (chart.chart center) radius ⊆ domain ∧
      ∃ graph : H1amb (ball (chart.chart center) radius),
        graph ∈ W12 (ball (chart.chart center) radius) ∧
        (scalar =ᵐ[volume.restrict (ball (chart.chart center) radius)] graph 0) ∧
        (∀ point ∈ ball (chart.chart center) radius,
          heightResidual (profileLapse scale) (WarpedGraph.gradientPairing base scalar scalar point)
            (height point) = prescribedCoordinate point) ∧
        ∀ point ∈ ball (chart.chart center) radius,
          (∑ first, ∑ second, coordinateCoupledPrincipal base (profileLapse scale) height scalar point first second *
            (tensor point first second + coordinateFluxWeight base (profileLapse scale) height scalar point *
              coordinateHessian base scalar point first second)) +
          viscosity * (∑ first, ∑ second, (base point)⁻¹ first second *
            coordinateHessian base scalar point first second) = capillarity * scalar point := by
  dsimp only
  let chart := interiorSmoothCoordinateChart center
  let base := chart.chart center
  let scalar := representative ∘ chart.chart.symm
  let interiorDomain := domain ∩ (𝓡∂ 3).interior M
  have hinteriorOpen : IsOpen ((𝓡∂ 3).interior M) := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
  have hdomainOpen : IsOpen interiorDomain := hopen.inter hinteriorOpen
  have hcenterSource : center ∈ chart.chart.source := mem_interiorSmoothCoordinateChart_source hcenter.2
  have hchartInterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point :=
    fun point hpoint => interiorEuclideanChart_source_subset_interior center hpoint
  obtain ⟨outerRadius, houterRadius, houterTarget, inverse, hinverse, hinverseEq,
      measureBound, hmeasureBound, hdomination, outerGraph, houterGraph, _, houterValue, _, _⟩ :=
    exists_interior_local_coordinate_map data hcompact center hcenter.2
  have hdomainNhds : chart.chart.symm ⁻¹' interiorDomain ∈ 𝓝 base :=
    chart.chart.tendsto_symm hcenterSource (hdomainOpen.mem_nhds hcenter)
  obtain ⟨radius, hradius, hclosed⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ball_mem_nhds base houterRadius) hdomainNhds)
  have hsubset : ball base radius ⊆ ball base outerRadius :=
    fun point hpoint => (hclosed (ball_subset_closedBall hpoint)).1
  have htarget : closedBall base radius ⊆ chart.chart.target :=
    fun point hpoint => houterTarget (ball_subset_closedBall (hclosed hpoint).1)
  have hinteriorInside (point : SpatialPoint) (hpoint : point ∈ ball base radius) :
      chart.chart.symm point ∈ interiorDomain := (hclosed (ball_subset_closedBall hpoint)).2
  have hinside : chart.chart.symm '' ball base radius ⊆ domain := by
    rintro _ ⟨point, hpoint, rfl⟩
    exact (hinteriorInside point hpoint).1
  let graphMap := (localGraphRestriction isOpen_ball.measurableSet (ball base radius)).comp outerGraph
  have hgraph : ∀ value, graphMap value ∈ W12 (ball base radius) :=
    fun value => localGraphRestriction_mem_W12 isOpen_ball.measurableSet isOpen_ball.measurableSet
      hsubset (outerGraph value) (houterGraph value)
  have hgraphValue : ∀ value, (graphMap value 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] (valueMap data hcompact value : M → ℝ) ∘ chart.chart.symm := by
    intro value
    exact (localGraphRestriction_ae isOpen_ball.measurableSet isOpen_ball.measurableSet hsubset
      (outerGraph value) 0).trans (ae_restrict_of_ae_restrict_of_subset hsubset (houterValue value))
  have hinverseSmall : EqOn inverse chart.chart.symm (ball base radius) :=
    fun point hpoint => hinverseEq point (hsubset hpoint)
  have hmeasureSmall : Measure.map inverse (volume.restrict (ball base radius)) ≤ measureBound • data.volume :=
    (Measure.map_mono (Measure.restrict_mono_set volume hsubset) hinverse).trans hdomination
  have hcoordinate := profileWithin_weak_coordinate_equation data hcompact D unique inside openInside chart hchartInterior
    base radius htarget hinside inverse hinverse hinverseSmall measureBound hmeasureBound hmeasureSmall
    graphMap hgraph hgraphValue scale hscale prescribed
      ((hprescribed.of_le (by simp)).contMDiffOn) hprescribed.continuous viscosity capillarity function hequation
  have hscalarValue : scalar =ᵐ[volume.restrict (ball base radius)] graphMap function 0 := by
    have hpulled := chart.intrinsic_ae_eq_in_coordinates data hchartInterior hopen.measurableSet
      isOpen_ball.measurableSet (ball_subset_closedBall.trans htarget)
      (fun point hpoint => (hinteriorInside point hpoint).1) hvalue
    exact hpulled.trans (hgraphValue function).symm
  have hscalarC2 : ContDiffOn ℝ 2 scalar (ball base radius) := by
    intro point hpoint
    apply (chart.scalar_contDiffAt_of_contMDiffAt_two representative
      (htarget (ball_subset_closedBall hpoint)) ?_).contDiffWithinAt
    exact (hC2 _ (hinteriorInside point hpoint)).contMDiffAt
      (hdomainOpen.mem_nhds (hinteriorInside point hpoint))
  have hmetricSymmetric : ∀ first second,
      (fun point => chart.metricInCoordinates data point first second) =
        (fun point => chart.metricInCoordinates data point second first) := by
    intro first second
    funext point
    exact chart.metricInCoordinates_symmetric data point first second
  have hclassical := trace_of_coordinate_weak_C2
    ⟨ball base radius, isOpen_ball⟩ (chart.metricInCoordinates data) (chart.tensorInCoordinates data)
    (prescribed ∘ chart.chart.symm)
    (fun point hpoint => (chart.metricInCoordinates_contDiffAt data
      (htarget (ball_subset_closedBall hpoint))).contDiffWithinAt)
    (fun point hpoint => (chart.tensorInCoordinates_contDiffAt data
      (htarget (ball_subset_closedBall hpoint))).contDiffWithinAt)
    (fun point hpoint => (chart.scalar_contDiffAt prescribed hprescribed
      (htarget (ball_subset_closedBall hpoint))).contDiffWithinAt)
    (fun point hpoint => chart.metricInCoordinates_posDef data (htarget (ball_subset_closedBall hpoint)))
    hmetricSymmetric scale hscale viscosity capillarity
    (graphMap function) (hgraph function) scalar hscalarC2 hscalarValue hcoordinate
  exact ⟨radius, hradius, htarget, hinside, graphMap function, hgraph function, hscalarValue,
    hclassical.1, hclassical.2⟩

end
end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
