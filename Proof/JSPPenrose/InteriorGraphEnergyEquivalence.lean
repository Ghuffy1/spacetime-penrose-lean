module

public import JSPPenrose.InteriorGeneratorEnergy
public import JSPPenrose.LocalChartMeasureDomination

/-!
The intrinsic H1 energy of a localized smooth scalar is bounded by the
norm of its actual interior chart graph. Together with the existing
forward estimate this gives two-sided local energy comparison with
constants selected before the scalar generator.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

local instance interiorGraphEquivalenceMeasurableSpace : MeasurableSpace M := borel M
local instance interiorGraphEquivalenceBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_interior_generator_graph_reverse_energy_neighborhood
    (data : SmoothInitialData M) (center : M) (hcenter : (𝓡∂ 3).IsInteriorPoint center) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ center ∈ neighborhood ∧
      ∃ hsource : neighborhood ⊆ (interiorSmoothCoordinateChart center).chart.source,
        ∀ (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
          (hcompact : HasCompactSupport cutoff) (hsubordinate : tsupport cutoff ⊆ neighborhood),
          ∃ constant : ℝ, 0 ≤ constant ∧
            ∀ (domain : Set M) (function : smoothGenerators domain),
              data.scalarH1Energy (localizedScalar cutoff function) ≤
                constant * ‖interiorGeneratorGraph (interiorSmoothCoordinateChart center) cutoff
                  hcutoff hcompact (hsubordinate.trans hsource) function‖ ^ 2 := by
  obtain ⟨region, hopen, hregionCenter, _hsource, _forward, measureBound,
      _hforward, hmeasureBound, coordinate, _inverse, hcoordinate, _hinverse,
      hcoordinateEq, _hinverseEq, hcoordinateMeasure, _hinverseMeasure⟩ :=
    data.exists_local_chart_measure_dominations center
  let chart := interiorSmoothCoordinateChart center
  let neighborhood := region ∩ chart.chart.source
  have hsource : neighborhood ⊆ chart.chart.source := inter_subset_right
  refine ⟨neighborhood, hopen.inter chart.chart.open_source,
    ⟨hregionCenter, mem_interiorSmoothCoordinateChart_source hcenter⟩, hsource, ?_⟩
  intro cutoff hcutoff hcompact hsubordinate
  let coordinateCompact := insert (chart.chart center) (chart.chart '' tsupport cutoff)
  have hcoordinateCompact : IsCompact coordinateCompact :=
    (hcompact.image_of_continuousOn
      (chart.chart.continuousOn.mono (hsubordinate.trans hsource))).insert _
  have hcoordinateNonempty : coordinateCompact.Nonempty := ⟨chart.chart center, Set.mem_insert _ _⟩
  have hcoordinateTarget : coordinateCompact ⊆ chart.chart.target := by
    intro point hpoint
    rcases hpoint with rfl | ⟨original, horiginal, rfl⟩
    · exact chart.chart.map_source (mem_interiorSmoothCoordinateChart_source hcenter)
    · exact chart.chart.map_source (hsource (hsubordinate horiginal))
  obtain ⟨_forwardBound, reverseBound, _hforwardBound, hreverseBound, hcomparison⟩ :=
    chart.exists_uniform_coordinate_H1_density_comparison data coordinateCompact
      hcoordinateCompact hcoordinateNonempty hcoordinateTarget
  have hreverseNonnegative : 0 ≤ reverseBound := zero_le_one.trans hreverseBound
  refine ⟨reverseBound * measureBound.toReal,
    mul_nonneg hreverseNonnegative ENNReal.toReal_nonneg, ?_⟩
  intro domain function
  let localized := localizedScalar cutoff function
  let zeroExtended := zeroExtendedScalar chart localized
  have hlocalizedSmooth := localizedScalar_contMDiff cutoff hcutoff function
  have hlocalizedCompact := localizedScalar_hasCompactSupport cutoff hcompact function
  have hlocalizedSource : tsupport localized ⊆ chart.chart.source :=
    (localizedScalar_tsupport cutoff function).trans (hsubordinate.trans hsource)
  have htest := localizedCoordinate_isTestFn chart cutoff hcutoff hcompact
    (hsubordinate.trans hsource) function
  have hzeroSmooth : ContDiff ℝ ∞ zeroExtended := htest.contDiff
  have hzeroDensityContinuous : Continuous (coordinateH1Density zeroExtended) := by
    have hgradient : Continuous (gradient zeroExtended) := by
      change Continuous (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm
        (fderiv ℝ zeroExtended point))
      exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp
        (hzeroSmooth.continuous_fderiv (by simp))
    exact (hzeroSmooth.continuous.pow 2).add (hgradient.norm.pow 2)
  have hzeroDensityCompact : HasCompactSupport (coordinateH1Density zeroExtended) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hcompact.image_of_continuousOn
        (chart.chart.continuousOn.mono (hsubordinate.trans hsource)))
    exact (zeroExtendedScalar_coordinateH1Density_support chart localized
      hlocalizedCompact hlocalizedSource).trans (image_mono (localizedScalar_tsupport cutoff function))
  have hzeroDensityIntegrable : Integrable (coordinateH1Density zeroExtended) volume :=
    hzeroDensityContinuous.integrable_of_hasCompactSupport hzeroDensityCompact
  have hmeasure : Measure.map coordinate (data.volume.restrict (tsupport cutoff)) ≤
      measureBound • (volume : Measure SpatialPoint) := by
    calc
      _ ≤ Measure.map coordinate (data.volume.restrict region) :=
        Measure.map_mono (Measure.restrict_mono_set data.volume
          (hsubordinate.trans inter_subset_left)) hcoordinate
      _ ≤ measureBound • volume.restrict ((extChartAt (𝓡∂ 3) center) '' region) := hcoordinateMeasure
      _ ≤ measureBound • volume := by gcongr; exact Measure.restrict_le_self
  have hscaled := hzeroDensityIntegrable.smul_measure hmeasureBound
  have hmapped := hscaled.mono_measure hmeasure
  have hpullback : Integrable (fun point => coordinateH1Density zeroExtended (coordinate point))
      (data.volume.restrict (tsupport cutoff)) := by
    simpa only [Function.comp_def] using hmapped.comp_measurable hcoordinate
  have hpointwise (point : M) (hpoint : point ∈ tsupport cutoff) :
      data.scalarH1Density localized point ≤
        reverseBound * coordinateH1Density zeroExtended (coordinate point) := by
    have hpointSource : point ∈ chart.chart.source := hsource (hsubordinate hpoint)
    have hcoordinatePoint : coordinate point = chart.chart point :=
      hcoordinateEq point (hsubordinate hpoint).1
    rw [hcoordinatePoint, zeroExtendedScalar_coordinateH1Density_eq_on_target chart localized
      (chart.chart.map_source hpointSource)]
    have h := (hcomparison localized hlocalizedSmooth (chart.chart point)
      (Or.inr ⟨point, hpoint, rfl⟩)).2
    rwa [chart.chart.left_inv hpointSource] at h
  have hlocalizedIntegrable := data.scalarH1Density_integrable localized hlocalizedSmooth hlocalizedCompact
  have hzeroOutside : ∀ point, point ∉ tsupport cutoff → data.scalarH1Density localized point = 0 := by
    intro point hpoint
    exact image_eq_zero_of_notMem_tsupport (fun h => hpoint
      (localizedScalar_tsupport cutoff function (data.scalarH1Density_support localized h)))
  have hmappedBound : (∫ point in tsupport cutoff,
      coordinateH1Density zeroExtended (coordinate point) ∂data.volume) ≤
        measureBound.toReal * ∫ point, coordinateH1Density zeroExtended point := by
    calc
      _ = ∫ point, coordinateH1Density zeroExtended point
          ∂Measure.map coordinate (data.volume.restrict (tsupport cutoff)) :=
        (integral_map hcoordinate.aemeasurable hmapped.aestronglyMeasurable).symm
      _ ≤ ∫ point, coordinateH1Density zeroExtended point ∂measureBound • volume :=
        integral_mono_measure hmeasure (Eventually.of_forall (coordinateH1Density_nonneg _)) hscaled
      _ = _ := integral_smul_measure _ _
  calc
    data.scalarH1Energy localized = ∫ point in tsupport cutoff,
        data.scalarH1Density localized point ∂data.volume :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzeroOutside).symm
    _ ≤ ∫ point in tsupport cutoff,
        reverseBound * coordinateH1Density zeroExtended (coordinate point) ∂data.volume :=
      integral_mono_ae (hlocalizedIntegrable.restrict (s := tsupport cutoff)) (hpullback.const_mul reverseBound)
        (ae_restrict_of_forall_mem (isClosed_tsupport cutoff).measurableSet hpointwise)
    _ = reverseBound * ∫ point in tsupport cutoff,
        coordinateH1Density zeroExtended (coordinate point) ∂data.volume := integral_const_mul _ _
    _ ≤ reverseBound * (measureBound.toReal * ∫ point, coordinateH1Density zeroExtended point) :=
      mul_le_mul_of_nonneg_left hmappedBound hreverseNonnegative
    _ = (reverseBound * measureBound.toReal) *
        ‖interiorGeneratorGraph chart cutoff hcutoff hcompact
          (hsubordinate.trans hsource) function‖ ^ 2 := by
      rw [interiorGeneratorGraph_norm_sq_eq_coordinateH1Integral]
      ring

theorem exists_interior_generator_graph_energy_equivalence_neighborhood
    (data : SmoothInitialData M) (center : M) (hcenter : (𝓡∂ 3).IsInteriorPoint center) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ center ∈ neighborhood ∧
      ∃ hsource : neighborhood ⊆ (interiorSmoothCoordinateChart center).chart.source,
        ∀ (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
          (hcompact : HasCompactSupport cutoff) (hsubordinate : tsupport cutoff ⊆ neighborhood),
          ∃ forward reverse : ℝ, 0 ≤ forward ∧ 0 ≤ reverse ∧
            ∀ (domain : Set M) (function : smoothGenerators domain),
              ‖interiorGeneratorGraph (interiorSmoothCoordinateChart center) cutoff hcutoff hcompact
                (hsubordinate.trans hsource) function‖ ^ 2 ≤
                  forward * data.scalarH1Energy (localizedScalar cutoff function) ∧
              data.scalarH1Energy (localizedScalar cutoff function) ≤
                reverse * ‖interiorGeneratorGraph (interiorSmoothCoordinateChart center) cutoff hcutoff
                  hcompact (hsubordinate.trans hsource) function‖ ^ 2 := by
  obtain ⟨forwardRegion, hforwardOpen, hforwardCenter, hforwardSource, hforwardEstimate⟩ :=
    exists_interior_generator_graph_energy_neighborhood data center hcenter
  obtain ⟨reverseRegion, hreverseOpen, hreverseCenter, hreverseSource, hreverseEstimate⟩ :=
    exists_interior_generator_graph_reverse_energy_neighborhood data center hcenter
  let neighborhood := forwardRegion ∩ reverseRegion
  have hsource : neighborhood ⊆ (interiorSmoothCoordinateChart center).chart.source :=
    inter_subset_left.trans hforwardSource
  refine ⟨neighborhood, hforwardOpen.inter hreverseOpen,
    ⟨hforwardCenter, hreverseCenter⟩, hsource, ?_⟩
  intro cutoff hcutoff hcompact hsubordinate
  obtain ⟨forward, hforward, hforwardBound⟩ :=
    hforwardEstimate cutoff hcutoff hcompact (hsubordinate.trans inter_subset_left)
  obtain ⟨reverse, hreverse, hreverseBound⟩ :=
    hreverseEstimate cutoff hcutoff hcompact (hsubordinate.trans inter_subset_right)
  exact ⟨forward, reverse, hforward, hreverse, fun domain function =>
    ⟨hforwardBound domain function, hreverseBound domain function⟩⟩

end

end JSPPenrose.ManifoldMixedGraph
