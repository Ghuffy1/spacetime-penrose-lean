module

public import JSPPenrose.IntrinsicViscousJangLocal
public import JSPPenrose.IntrinsicH1LocalCoordinates

/-!
Every interior point of the intrinsic generator domain has a concrete
coordinate H1 graph satisfying the viscous Jang divergence equation.
The chart, radius, inverse measure bound, and weak graph all come from
the existing geometric coordinate construction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance viscousNeighborhoodMeasurableSpace : MeasurableSpace M := borel M
local instance viscousNeighborhoodBorelSpace : BorelSpace M := ⟨rfl⟩

private def restrictViscousGraph (larger smaller : Set SpatialPoint) (hlarger : MeasurableSet larger) :
    H1amb larger →L[ℝ] H1amb smaller :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => L2D smaller)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun index => (restrictL2 (Ω := smaller)).comp
      ((extendL2 hlarger).toContinuousLinearMap.comp
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => L2D larger) index)))

private theorem restrictViscousGraph_ae
    {larger smaller : Set SpatialPoint} (hlarger : MeasurableSet larger)
    (hsmaller : MeasurableSet smaller) (hsubset : smaller ⊆ larger)
    (value : H1amb larger) (index : Fin 4) :
    (restrictViscousGraph larger smaller hlarger value index : SpatialPoint → ℝ)
      =ᵐ[volume.restrict smaller] (value index : SpatialPoint → ℝ) := by
  change (restrictL2 (Ω := smaller) (extendL2 hlarger (value index)) : SpatialPoint → ℝ)
    =ᵐ[volume.restrict smaller] (value index : SpatialPoint → ℝ)
  exact coeFn_restrictL2_extendL2_of_subset hlarger hsmaller hsubset (value index)

private theorem restrictViscousGraph_mem_W12
    {larger smaller : Set SpatialPoint} (hlarger : MeasurableSet larger)
    (hsmaller : MeasurableSet smaller) (hsubset : smaller ⊆ larger)
    (value : H1amb larger) (hvalue : value ∈ W12 larger) :
    restrictViscousGraph larger smaller hlarger value ∈ W12 smaller := by
  let restricted := restrictViscousGraph larger smaller hlarger value
  have hweak : HasWeakGradOn smaller (restricted 0) (fun direction => restricted direction.succ) :=
    (HasWeakGradOn.mono hsubset (EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hvalue)).congr_ae
      (restrictViscousGraph_ae hlarger hsmaller hsubset value 0).symm
      (fun direction => (restrictViscousGraph_ae hlarger hsmaller hsubset value direction.succ).symm)
  have hnew := EllipticPdes.Extension.mem_W12_of_hasWeakGradOn (Lp.memLp (restricted 0))
    (fun direction => Lp.memLp (restricted direction.succ)) hweak
  have hequal : (WithLp.toLp 2 (Fin.cons ((Lp.memLp (restricted 0)).toLp (restricted 0))
      (fun direction => (Lp.memLp (restricted direction.succ)).toLp (restricted direction.succ))) :
        H1amb smaller) = restricted := by
    apply PiLp.ext
    intro index
    refine Fin.cases ?_ (fun direction => ?_) index
    · simpa only [PiLp.toLp_apply, Fin.cons_zero] using Lp.toLp_coeFn (restricted 0) (Lp.memLp _)
    · simpa only [PiLp.toLp_apply, Fin.cons_succ] using
        Lp.toLp_coeFn (restricted direction.succ) (Lp.memLp _)
  rw [hequal] at hnew
  exact hnew

theorem exists_interior_viscous_jang_neighborhood
    {domain : Set M} (data : SmoothInitialData M) (hopen : IsOpen domain)
    (hcompact : IsCompact (closure domain))
    (center : M) (hcenter : center ∈ domain) (hinterior : (𝓡∂ 3).IsInteriorPoint center)
    (viscosity parameter : ℝ) (function : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      jangFluxFunctional data hcompact function test + viscosity * dirichletForm data hcompact function test +
        parameter * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
          -inner ℝ (jangTensorSource data hcompact function) (valueMap data hcompact test)) :
    let chart := interiorSmoothCoordinateChart center
    ∃ radius : ℝ, 0 < radius ∧ closedBall (chart.chart center) radius ⊆ chart.chart.target ∧
      (∀ point ∈ closedBall (chart.chart center) radius, chart.chart.symm point ∈ domain) ∧
      ∃ graph : H1amb (ball (chart.chart center) radius), graph ∈ W12 (ball (chart.chart center) radius) ∧
        (graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball (chart.chart center) radius)]
          (valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm ∧
        ∃ forcing : L2D (ball (chart.chart center) radius),
          (forcing : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball (chart.chart center) radius)]
            (fun point => chart.volumeDensity data point *
              (-jangTensorSource data hcompact function (chart.chart.symm point) -
                parameter * valueMap data hcompact function (chart.chart.symm point))) ∧
          ∀ test : SpatialPoint → ℝ, IsTestFn (ball (chart.chart center) radius) test →
            (∫ point in ball (chart.chart center) radius,
              inner ℝ (chart.jangCoordinateFlux data viscosity point
                (coordinateGradientMap (ball (chart.chart center) radius) graph point)) (gradient test point)) =
              ∫ point in ball (chart.chart center) radius, forcing point * test point := by
  dsimp only
  let chart := interiorSmoothCoordinateChart center
  let base := chart.chart center
  obtain ⟨outerRadius, houterPositive, houterTarget, inverse, hinverse, hinverseEq,
    measureBound, hmeasureBound, hdomination, outerGraph, houterGraph,
    _houterValueClass, houterValue, _houterWeak, _constant, _hconstant, _hbound⟩ :=
      exists_interior_local_coordinate_map data hcompact center hinterior
  have hsourceCenter : center ∈ chart.chart.source := mem_interiorSmoothCoordinateChart_source hinterior
  have hpreimage : chart.chart.symm ⁻¹' domain ∈ 𝓝 base :=
    (chart.chart.tendsto_symm hsourceCenter) (hopen.mem_nhds hcenter)
  obtain ⟨radius, hradius, hclosed⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ball_mem_nhds base houterPositive) hpreimage)
  have hclosedOuter : closedBall base radius ⊆ ball base outerRadius :=
    fun point hpoint => (hclosed hpoint).1
  have hsubset : ball base radius ⊆ ball base outerRadius := ball_subset_closedBall.trans hclosedOuter
  have htarget : closedBall base radius ⊆ chart.chart.target :=
    hclosedOuter.trans (ball_subset_closedBall.trans houterTarget)
  have hinside : ∀ point ∈ closedBall base radius, chart.chart.symm point ∈ domain :=
    fun point hpoint => (hclosed hpoint).2
  let localGraph := (restrictViscousGraph (ball base outerRadius) (ball base radius)
    isOpen_ball.measurableSet).comp outerGraph
  have hgraph : ∀ value, localGraph value ∈ W12 (ball base radius) :=
    fun value => restrictViscousGraph_mem_W12 isOpen_ball.measurableSet isOpen_ball.measurableSet
      hsubset (outerGraph value) (houterGraph value)
  have hvalue : ∀ value, (localGraph value 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] (valueMap data hcompact value : M → ℝ) ∘ chart.chart.symm := by
    intro value
    have hsmall : (outerGraph value 0 : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball base radius)] (valueMap data hcompact value : M → ℝ) ∘ chart.chart.symm :=
      ae_restrict_of_ae_restrict_of_subset hsubset (houterValue value)
    exact Filter.EventuallyEq.trans
      (restrictViscousGraph_ae isOpen_ball.measurableSet isOpen_ball.measurableSet hsubset (outerGraph value) 0)
      hsmall
  have hsmallDomination : Measure.map inverse (volume.restrict (ball base radius)) ≤
      measureBound • data.volume :=
    (Measure.map_mono (Measure.restrict_mono_set volume hsubset) hinverse).trans hdomination
  have hsmallInverse : EqOn inverse chart.chart.symm (ball base radius) :=
    fun point hpoint => hinverseEq point (hsubset hpoint)
  have hchartInterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point :=
    fun point hpoint => interiorEuclideanChart_source_subset_interior center hpoint
  have hinsideImage : chart.chart.symm '' ball base radius ⊆ domain := by
    rintro _ ⟨point, hpoint, rfl⟩
    exact hinside point (ball_subset_closedBall hpoint)
  obtain ⟨forcing, hforcing, hlocal⟩ := exists_local_viscous_jang_equation data hcompact chart hchartInterior
    base radius hradius htarget hinsideImage inverse hinverse hsmallInverse measureBound hmeasureBound
    hsmallDomination localGraph hgraph hvalue viscosity parameter function hequation
  exact ⟨radius, hradius, htarget, hinside, localGraph function, hgraph function, hvalue function,
    forcing, hforcing, hlocal⟩

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
