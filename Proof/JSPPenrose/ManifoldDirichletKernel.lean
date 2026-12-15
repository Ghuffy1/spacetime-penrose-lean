module

public import JSPPenrose.ManifoldAEConstancy
public import JSPPenrose.ManifoldMixedGenerators
public import JSPPenrose.WeakGradientConstancy
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Coordinate almost everywhere constants transport to an actual manifold
value through the measured chart map. Strong L2 limits of the actual
smooth Dirichlet generators retain zero value on the exterior end.
Connectedness of the full manifold interior then kills the constant.

Local constancy of the completed graph is an explicit remaining input.
The existing local kernel lemmas derive it from convergent chart graphs
and vanishing intrinsic gradient energy. This file proves the global
gluing and the Dirichlet support passage, including the null boundary.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Set TopologicalSpace
open scoped Topology Manifold ContDiff ENNReal

namespace JSPPenrose

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance manifoldDirichletKernelMeasurableSpace : MeasurableSpace M := borel M
local instance manifoldDirichletKernelBorelSpace : BorelSpace M := ⟨rfl⟩

namespace ManifoldAEConstancy

theorem chart_ae_constant_on_neighborhood
    (data : SmoothInitialData M) (chart : SmoothCoordinateChart M)
    (neighborhood : Set M) (hopen : IsOpen neighborhood)
    (hsource : neighborhood ⊆ chart.chart.source)
    (coordinate : M → SpatialPoint) (hcoordinate : Measurable coordinate)
    (hcoordinateEq : EqOn coordinate chart.chart neighborhood)
    (region : Set SpatialPoint)
    (hdomination : Measure.map coordinate (data.volume.restrict neighborhood) ≪
      volume.restrict region)
    (function : M → ℝ) (constant : ℝ)
    (hconstant : (fun point => function (chart.chart.symm point))
      =ᵐ[volume.restrict region] (fun _ => constant)) :
    function =ᵐ[data.volume.restrict neighborhood] (fun _ => constant) := by
  have hmapped := hdomination.ae_eq hconstant
  have hpullback := ae_eq_comp hcoordinate.aemeasurable hmapped
  filter_upwards [hpullback, ae_restrict_mem hopen.measurableSet] with point hpoint hmember
  change function (chart.chart.symm (coordinate point)) = constant at hpoint
  rwa [hcoordinateEq hmember, chart.chart.left_inv (hsource hmember)] at hpoint

theorem chart_ae_constant_on_neighborhood_of_measure_bound
    (data : SmoothInitialData M) (chart : SmoothCoordinateChart M)
    (neighborhood : Set M) (hopen : IsOpen neighborhood)
    (hsource : neighborhood ⊆ chart.chart.source)
    (coordinate : M → SpatialPoint) (hcoordinate : Measurable coordinate)
    (hcoordinateEq : EqOn coordinate chart.chart neighborhood)
    (region : Set SpatialPoint) (bound : ℝ≥0∞)
    (hdomination : Measure.map coordinate (data.volume.restrict neighborhood) ≤
      bound • volume.restrict region)
    (function : M → ℝ) (constant : ℝ)
    (hconstant : (fun point => function (chart.chart.symm point))
      =ᵐ[volume.restrict region] (fun _ => constant)) :
    function =ᵐ[data.volume.restrict neighborhood] (fun _ => constant) :=
  chart_ae_constant_on_neighborhood data chart neighborhood hopen hsource coordinate
    hcoordinate hcoordinateEq region (Measure.absolutelyContinuous_of_le_smul hdomination)
    function constant hconstant

theorem exists_intrinsic_constant_neighborhood_of_coordinate_constant
    (data : SmoothInitialData M) (center : M)
    (hcenter : (𝓡∂ 3).IsInteriorPoint center) (function : M → ℝ)
    (radius : ℝ) (hradius : 0 < radius) (constant : ℝ)
    (hconstant : (fun point => function ((interiorSmoothCoordinateChart center).chart.symm point))
      =ᵐ[volume.restrict (Metric.ball ((interiorSmoothCoordinateChart center).chart center) radius)]
        (fun _ => constant)) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ center ∈ neighborhood ∧
      neighborhood ⊆ (𝓡∂ 3).interior M ∧
        function =ᵐ[data.volume.restrict neighborhood] (fun _ => constant) := by
  let chart := interiorSmoothCoordinateChart center
  let coordinateBall := Metric.ball (chart.chart center) radius
  obtain ⟨region, hregion, hcenterRegion, _hregionSource, forward, backward,
    _hforward, _hbackward, coordinate, inverse, hcoordinate, _hinverse,
    hcoordinateEq, _hinverseEq, hdomination, _hinverseDomination⟩ :=
    data.exists_local_chart_measure_dominations center
  have habsolute : Measure.map coordinate (data.volume.restrict region) ≪ volume :=
    (Measure.absolutelyContinuous_of_le_smul hdomination).trans
      Measure.restrict_le_self.absolutelyContinuous
  have hconstantImp : ∀ᵐ point ∂volume,
      point ∈ coordinateBall → function (chart.chart.symm point) = constant :=
    (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hconstant
  have hmapped : ∀ᵐ point ∂Measure.map coordinate (data.volume.restrict region),
      point ∈ coordinateBall → function (chart.chart.symm point) = constant :=
    habsolute.ae_le hconstantImp
  have hpullback := ae_of_ae_map hcoordinate.aemeasurable hmapped
  let neighborhood := region ∩ (chart.chart.source ∩ chart.chart ⁻¹' coordinateBall)
  have hopen : IsOpen neighborhood :=
    hregion.inter (chart.chart.isOpen_inter_preimage Metric.isOpen_ball)
  have hpoint : center ∈ neighborhood :=
    ⟨hcenterRegion, mem_interiorSmoothCoordinateChart_source hcenter,
      Metric.mem_ball_self hradius⟩
  have hsubset : neighborhood ⊆ (𝓡∂ 3).interior M :=
    fun _ hp => interiorEuclideanChart_source_subset_interior center hp.2.1
  refine ⟨neighborhood, hopen, hpoint, hsubset, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hpullback,
    ae_restrict_mem hopen.measurableSet] with point hvalue hmember
  have hcoordinateValue : coordinate point = chart.chart point := by
    simpa only [chart, interiorSmoothCoordinateChart, interiorEuclideanChart_coe] using
      hcoordinateEq point hmember.1
  have hinside : coordinate point ∈ coordinateBall := by
    rw [hcoordinateValue]
    exact hmember.2.2
  specialize hvalue hinside
  rwa [hcoordinateValue, chart.chart.left_inv hmember.2.1] at hvalue

theorem ae_constant_on_manifold_of_interior_local_constants [PreconnectedSpace M]
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M) (function : M → ℝ)
    (hlocal : ∀ point ∈ (𝓡∂ 3).interior M,
      ∃ neighborhood : Set M, IsOpen neighborhood ∧ point ∈ neighborhood ∧
        neighborhood ⊆ (𝓡∂ 3).interior M ∧ ∃ constant : ℝ,
          function =ᵐ[data.volume.restrict neighborhood] (fun _ => constant)) :
    ∃ constant : ℝ, function =ᵐ[data.volume] (fun _ => constant) := by
  obtain ⟨constant, hequal⟩ := ae_constant_on_intrinsic_open_domain data endChart
    ((𝓡∂ 3).interior M) ((𝓡∂ 3).isOpen_interior (n := ∞) (by simp))
    manifoldInterior_isPreconnected function hlocal
  exact ⟨constant, by simpa only [data.volume_restrict_interior endChart] using hequal⟩

end ManifoldAEConstancy

namespace ManifoldMixedGraph

theorem lp_limit_zero_on_open_region
    {X : Type*} [MeasurableSpace X] (measure : Measure X) (region : Set X)
    (sequence : ℕ → Lp ℝ 2 measure) (limit : Lp ℝ 2 measure)
    (htendsto : Tendsto sequence atTop (𝓝 limit))
    (hzero : ∀ index,
      (sequence index : X → ℝ) =ᵐ[measure.restrict region] (0 : X → ℝ)) :
    (limit : X → ℝ) =ᵐ[measure.restrict region] (0 : X → ℝ) := by
  let restrict : Lp ℝ 2 measure →L[ℝ] Lp ℝ 2 (measure.restrict region) :=
    LpToLpRestrictCLM X ℝ ℝ measure 2 region
  have hrestricted (index : ℕ) : restrict (sequence index) = 0 := by
    apply Lp.ext
    exact (LpToLpRestrictCLM_coeFn ℝ region (sequence index)).trans
      ((hzero index).trans (Lp.coeFn_zero ℝ 2 (measure.restrict region)).symm)
  have hrestrictedLimit : restrict limit = 0 := by
    have hlimit := (restrict.continuous.tendsto limit).comp htendsto
    have hconstant : Tendsto (fun _ : ℕ => (0 : Lp ℝ 2 (measure.restrict region)))
        atTop (𝓝 (restrict limit)) := by
      simpa only [Function.comp_def, hrestricted] using hlimit
    exact tendsto_nhds_unique hconstant tendsto_const_nhds
  exact (LpToLpRestrictCLM_coeFn ℝ region limit).symm.trans (by
    change (restrict limit : X → ℝ) =ᵐ[measure.restrict region] (0 : X → ℝ)
    rw [hrestrictedLimit]
    exact Lp.coeFn_zero ℝ 2 (measure.restrict region))

theorem lp_limit_zero_on_outerTail
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M) (radius : ℝ)
    (hradius : endChart.radius ≤ radius)
    (sequence : ℕ → smoothGenerators (interior (endChart.outerTail radius)ᶜ))
    (classes : ℕ → Lp ℝ 2 data.volume) (limit : Lp ℝ 2 data.volume)
    (hclasses : ∀ index, (classes index : M → ℝ) =ᵐ[data.volume] (sequence index : M → ℝ))
    (htendsto : Tendsto classes atTop (𝓝 limit)) :
    (limit : M → ℝ) =ᵐ[data.volume.restrict (endChart.outerTail radius)] (0 : M → ℝ) := by
  apply lp_limit_zero_on_open_region data.volume (endChart.outerTail radius) classes limit htendsto
  intro index
  filter_upwards [ae_restrict_of_ae (hclasses index),
    ae_restrict_mem (endChart.outerTail_isOpen hradius).measurableSet]
    with point hclass htail
  rw [hclass]
  apply image_eq_zero_of_notMem_tsupport
  intro hsupport
  exact (interior_subset ((sequence index).property.2 hsupport)) htail

theorem zero_limit_of_interior_local_constants [PreconnectedSpace M]
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (radius : ℝ) (hradius : endChart.radius ≤ radius)
    (sequence : ℕ → smoothGenerators (interior (endChart.outerTail radius)ᶜ))
    (classes : ℕ → Lp ℝ 2 data.volume) (limit : Lp ℝ 2 data.volume)
    (hclasses : ∀ index, (classes index : M → ℝ) =ᵐ[data.volume] (sequence index : M → ℝ))
    (htendsto : Tendsto classes atTop (𝓝 limit))
    (hlocal : ∀ point ∈ (𝓡∂ 3).interior M,
      ∃ neighborhood : Set M, IsOpen neighborhood ∧ point ∈ neighborhood ∧
        neighborhood ⊆ (𝓡∂ 3).interior M ∧ ∃ constant : ℝ,
          (limit : M → ℝ) =ᵐ[data.volume.restrict neighborhood] (fun _ => constant)) :
    limit = 0 := by
  letI : SecondCountableTopology M := endChart.secondCountableTopology
  letI : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  obtain ⟨constant, hconstant⟩ :=
    ManifoldAEConstancy.ae_constant_on_manifold_of_interior_local_constants
      data endChart (limit : M → ℝ) hlocal
  have hzero := lp_limit_zero_on_outerTail data endChart radius hradius
    sequence classes limit hclasses htendsto
  have hopen := endChart.outerTail_isOpen hradius
  have hconstantZero : constant = 0 :=
    ManifoldAEConstancy.constants_eq_on_overlap (limit : M → ℝ) hopen hopen
      (by simpa only [inter_self] using endChart.outerTail_nonempty radius) constant 0
      (ae_restrict_of_ae hconstant) hzero
  apply Lp.ext
  have hzeroGlobal : (limit : M → ℝ) =ᵐ[data.volume] (0 : M → ℝ) := by
    change (limit : M → ℝ) =ᵐ[data.volume] (fun _ => (0 : ℝ))
    simpa only [hconstantZero] using hconstant
  exact hzeroGlobal.trans (Lp.coeFn_zero ℝ 2 data.volume).symm

theorem zero_limit_of_coordinate_local_constants [PreconnectedSpace M]
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (radius : ℝ) (hradius : endChart.radius ≤ radius)
    (sequence : ℕ → smoothGenerators (interior (endChart.outerTail radius)ᶜ))
    (classes : ℕ → Lp ℝ 2 data.volume) (limit : Lp ℝ 2 data.volume)
    (hclasses : ∀ index, (classes index : M → ℝ) =ᵐ[data.volume] (sequence index : M → ℝ))
    (htendsto : Tendsto classes atTop (𝓝 limit))
    (hlocal : ∀ center ∈ (𝓡∂ 3).interior M, ∃ localRadius : ℝ, 0 < localRadius ∧
      ∃ constant : ℝ,
        (fun point => limit ((interiorSmoothCoordinateChart center).chart.symm point))
          =ᵐ[volume.restrict
            (Metric.ball ((interiorSmoothCoordinateChart center).chart center) localRadius)]
              (fun _ => constant)) :
    limit = 0 := by
  apply zero_limit_of_interior_local_constants data endChart radius hradius sequence classes limit
    hclasses htendsto
  intro center hcenter
  obtain ⟨localRadius, hlocalRadius, constant, hconstant⟩ := hlocal center hcenter
  obtain ⟨neighborhood, hopen, hpoint, hsubset, hequal⟩ :=
    ManifoldAEConstancy.exists_intrinsic_constant_neighborhood_of_coordinate_constant
      data center hcenter (limit : M → ℝ) localRadius hlocalRadius constant hconstant
  exact ⟨neighborhood, hopen, hpoint, hsubset, constant, hequal⟩

theorem zero_limit_of_local_zero_weak_derivative [PreconnectedSpace M]
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (radius : ℝ) (hradius : endChart.radius ≤ radius)
    (sequence : ℕ → smoothGenerators (interior (endChart.outerTail radius)ᶜ))
    (classes : ℕ → Lp ℝ 2 data.volume) (limit : Lp ℝ 2 data.volume)
    (hclasses : ∀ index, (classes index : M → ℝ) =ᵐ[data.volume] (sequence index : M → ℝ))
    (htendsto : Tendsto classes atTop (𝓝 limit))
    (hlocal : ∀ center ∈ (𝓡∂ 3).interior M, ∃ localRadius : ℝ, 0 < localRadius ∧
      IntegrableOn (fun point => limit ((interiorSmoothCoordinateChart center).chart.symm point))
        (Metric.ball ((interiorSmoothCoordinateChart center).chart center) localRadius) volume ∧
      EllipticPdes.HasWeakFDerivOn
        ⟨Metric.ball ((interiorSmoothCoordinateChart center).chart center) localRadius,
          Metric.isOpen_ball⟩
        (fun point => limit ((interiorSmoothCoordinateChart center).chart.symm point))
        (0 : SpatialPoint → SpatialPoint →L[ℝ] ℝ) volume) :
    limit = 0 := by
  apply zero_limit_of_coordinate_local_constants data endChart radius hradius sequence classes limit
    hclasses htendsto
  intro center hcenter
  obtain ⟨localRadius, hlocalRadius, hintegrable, hweak⟩ := hlocal center hcenter
  obtain ⟨constant, hconstant⟩ := WeakGradientConstancy.ae_constant_of_zero_weak_derivative_ball
    ((interiorSmoothCoordinateChart center).chart center) hlocalRadius
    (fun point => limit ((interiorSmoothCoordinateChart center).chart.symm point)) hintegrable hweak
  exact ⟨localRadius, hlocalRadius, constant, hconstant⟩

end ManifoldMixedGraph

end JSPPenrose

end
