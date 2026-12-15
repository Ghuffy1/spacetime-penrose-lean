module

public import JSPPenrose.InteriorGeneratorEnergy
public import JSPPenrose.IntrinsicScalarEnergy
public import EllipticPdes.Regularity.Interior.EnergyBound
public import EllipticPdes.Extension.Reflect

/-!
Local Dirichlet membership derived from the actual intrinsic generators.
A smooth interior chart and a supported cutoff give the coordinate graph.
Its compact inverse-measure and metric bounds imply continuity on the
intrinsic completion. The geometric domain-side hypothesis puts every
smooth localized generator in Cc-infinity of the coordinate region.
Closedness then proves H01 membership for the completed graph.

The sphere-flattening chart must still supply the geometric hypotheses.
No trace or completed H01 hypothesis is used by this construction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance artificialDirichletMeasurableSpace : MeasurableSpace M := borel M
local instance artificialDirichletBorelSpace : BorelSpace M := ⟨rfl⟩

def restrictAmbientH1 (region : Set SpatialPoint) :
    H1amb (univ : Set SpatialPoint) →L[ℝ] H1amb region :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => L2D region)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun index =>
      (restrictL2 (Ω := region)).comp
        ((extendL2 MeasurableSet.univ).toContinuousLinearMap.comp
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => L2D (univ : Set SpatialPoint)) index)))

theorem restrictAmbientH1_ae (region : Set SpatialPoint) (hregion : MeasurableSet region)
    (graph : H1amb (univ : Set SpatialPoint)) (index : Fin 4) :
    (restrictAmbientH1 region graph index : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
      (graph index : SpatialPoint → ℝ) := by
  change (restrictL2 (Ω := region) (extendL2 MeasurableSet.univ (graph index)) : SpatialPoint → ℝ)
    =ᵐ[volume.restrict region] (graph index : SpatialPoint → ℝ)
  exact coeFn_restrictL2_extendL2_of_subset MeasurableSet.univ hregion (subset_univ _) _

theorem localizedCoordinate_isTestFn_of_domain_side
    {domain : Set M} (chart : SmoothCoordinateChart M) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff) (hsupport : HasCompactSupport cutoff)
    (hsource : tsupport cutoff ⊆ chart.chart.source) (region : Set SpatialPoint)
    (hside : MapsTo chart.chart (domain ∩ tsupport cutoff) region)
    (function : smoothGenerators domain) :
    IsTestFn region (zeroExtendedScalar chart (localizedScalar cutoff function)) := by
  have hwhole := localizedCoordinate_isTestFn chart cutoff hcutoff hsupport hsource function
  refine ⟨hwhole.1, hwhole.2.1, ?_⟩
  intro point hpoint
  obtain ⟨original, horiginal, rfl⟩ := zeroExtendedScalar_tsupport_subset chart
    (localizedScalar cutoff function) (localizedScalar_hasCompactSupport cutoff hsupport function)
    ((localizedScalar_tsupport cutoff function).trans hsource) hpoint
  apply hside
  refine ⟨?_, localizedScalar_tsupport cutoff function horiginal⟩
  exact function.property.2 (tsupport_mul_subset_right horiginal)

theorem restrictAmbientH1_testGraph
    {region : Set SpatialPoint} (hregion : MeasurableSet region)
    {test : SpatialPoint → ℝ} (hwhole : IsTestFn (univ : Set SpatialPoint) test)
    (hlocal : IsTestFn region test) :
    restrictAmbientH1 region hwhole.testGraph = hlocal.testGraph := by
  apply PiLp.ext
  intro index
  apply Lp.ext
  refine Fin.cases ?_ (fun direction => ?_) index
  · have hfirst := restrictAmbientH1_ae region hregion hwhole.testGraph 0
    have hwholeValue : (hwhole.testGraph 0 : SpatialPoint → ℝ) =ᵐ[volume] test := by
      simpa only [IsTestFn.testGraph_zero, Measure.restrict_univ] using hwhole.coeFn_testCls
    have hlast : (hlocal.testGraph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region] test := by
      simpa only [IsTestFn.testGraph_zero] using hlocal.coeFn_testCls
    exact (hfirst.trans (ae_restrict_of_ae hwholeValue)).trans hlast.symm
  · have hfirst := restrictAmbientH1_ae region hregion hwhole.testGraph direction.succ
    have hwholePartial : (hwhole.testGraph direction.succ : SpatialPoint → ℝ)
        =ᵐ[volume] partialD direction test := by
      simpa only [IsTestFn.testGraph_succ, Measure.restrict_univ] using hwhole.coeFn_partialCls direction
    have hlast : (hlocal.testGraph direction.succ : SpatialPoint → ℝ)
        =ᵐ[volume.restrict region] partialD direction test := by
      simpa only [IsTestFn.testGraph_succ] using hlocal.coeFn_partialCls direction
    exact (hfirst.trans (ae_restrict_of_ae hwholePartial)).trans hlast.symm

theorem exists_localized_H01_map
    {domain : Set M} (data : SmoothInitialData M) (hdomainCompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff) (hsupport : HasCompactSupport cutoff)
    (hsource : tsupport cutoff ⊆ chart.chart.source)
    (region : Set SpatialPoint) (hregionOpen : IsOpen region)
    (hside : MapsTo chart.chart (domain ∩ tsupport cutoff) region)
    (compact : Set SpatialPoint) (hcompact : IsCompact compact) (hnonempty : compact.Nonempty)
    (htarget : compact ⊆ chart.chart.target) (hcoordinateSupport : chart.chart '' tsupport cutoff ⊆ compact)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm compact)
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict compact) ≤ measureBound • data.volume) :
    ∃ localGraph : IntrinsicH1 data domain hdomainCompact →L[ℝ] H1amb region,
      (∀ generator : EnergyGenerator data domain hdomainCompact,
        localGraph generator = restrictAmbientH1 region
          (interiorGeneratorGraph chart cutoff hcutoff hsupport hsource
            (EnergyGenerator.toSmooth data hdomainCompact generator))) ∧
      (∀ function, localGraph function ∈ H01 region) ∧
      (∀ function (direction : SpatialIndex), HasWeakDeriv direction
        (extendL2 hregionOpen.measurableSet (localGraph function 0))
        (extendL2 hregionOpen.measurableSet (localGraph function direction.succ))) ∧
      ∀ generator : EnergyGenerator data domain hdomainCompact,
        (localGraph generator 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
          zeroExtendedScalar chart
            (localizedScalar cutoff (EnergyGenerator.toSmooth data hdomainCompact generator)) := by
  have hregion : MeasurableSet region := hregionOpen.measurableSet
  obtain ⟨comparison, _reverse, hcomparison, _hreverse, hpointwise⟩ :=
    chart.exists_uniform_coordinate_H1_density_comparison data compact hcompact hnonempty htarget
  obtain ⟨localBound, hlocalBound, hlocalEstimate⟩ :=
    exists_localized_scalar_energy_bound data cutoff hcutoff hsupport
  let graphBound := comparison * measureBound.toReal * localBound
  have hgraphBound : 0 ≤ graphBound :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hcomparison) ENNReal.toReal_nonneg) hlocalBound
  have hgraphEstimate (function : smoothGenerators domain) :
      ‖interiorGeneratorGraph chart cutoff hcutoff hsupport hsource function‖ ^ 2 ≤
        graphBound * data.scalarH1Energy (function : M → ℝ) := by
    let localized : M → ℝ := localizedScalar cutoff function
    have hlocalized : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ localized :=
      localizedScalar_contMDiff cutoff hcutoff function
    have hlocalizedSupport : HasCompactSupport localized :=
      localizedScalar_hasCompactSupport cutoff hsupport function
    have hcoordinateIntegrable : IntegrableOn (coordinateH1Density (localized ∘ chart.chart.symm))
        compact volume :=
      ((chart.coordinateH1Density_continuousOn localized hlocalized).mono htarget).integrableOn_compact hcompact
    rw [interiorGeneratorGraph_norm_sq_eq_compact_coordinateH1Integral]
    calc
      (∫ point in chart.chart '' tsupport cutoff,
          coordinateH1Density (localized ∘ chart.chart.symm) point) ≤
          ∫ point in compact, coordinateH1Density (localized ∘ chart.chart.symm) point :=
        integral_mono_measure (Measure.restrict_mono_set volume hcoordinateSupport)
          (Eventually.of_forall (coordinateH1Density_nonneg _)) hcoordinateIntegrable
      _ ≤ comparison * measureBound.toReal * data.scalarH1Energy localized :=
        chart.coordinate_H1_integral_le_of_inverse_measure_bound data compact hcompact htarget
          inverse hinverse hinverseEq measureBound hmeasureBound hdomination comparison
          (zero_le_one.trans hcomparison) localized hlocalized hlocalizedSupport
          (fun point hpoint => (hpointwise localized hlocalized point hpoint).1)
      _ ≤ (comparison * measureBound.toReal) *
          (localBound * data.scalarH1Energy (function : M → ℝ)) :=
        mul_le_mul_of_nonneg_left (hlocalEstimate domain hdomainCompact function)
          (mul_nonneg (zero_le_one.trans hcomparison) ENNReal.toReal_nonneg)
      _ = graphBound * data.scalarH1Energy (function : M → ℝ) := by
        dsimp only [graphBound]
        ring
  let rawGraph := interiorGeneratorGraph chart cutoff hcutoff hsupport hsource (domain := domain)
  let energyLinear : EnergyGenerator data domain hdomainCompact →ₗ[ℝ]
      H1amb (univ : Set SpatialPoint) :=
    { toFun := fun function => rawGraph (EnergyGenerator.toSmooth data hdomainCompact function)
      map_add' := fun first second => rawGraph.map_add _ _
      map_smul' := fun scalar function => rawGraph.map_smul scalar _ }
  let energyGraph : EnergyGenerator data domain hdomainCompact →L[ℝ]
      H1amb (univ : Set SpatialPoint) :=
    energyLinear.mkContinuous (Real.sqrt graphBound) (by
      intro function
      apply (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      change ‖rawGraph (EnergyGenerator.toSmooth data hdomainCompact function)‖ ^ 2 ≤
        (Real.sqrt graphBound * ‖function‖) ^ 2
      rw [mul_pow, Real.sq_sqrt hgraphBound, EnergyGenerator.norm_sq]
      exact hgraphEstimate (EnergyGenerator.toSmooth data hdomainCompact function))
  let localGraph := (restrictAmbientH1 region).comp energyGraph.fromCompletion
  have hcoe (generator : EnergyGenerator data domain hdomainCompact) :
      localGraph generator = restrictAmbientH1 region (rawGraph (EnergyGenerator.toSmooth data hdomainCompact generator)) := by
    change restrictAmbientH1 region (energyGraph.fromCompletion generator) = _
    rw [ContinuousLinearMap.fromCompletion_apply_coe]
    rfl
  have hdirichlet (function : IntrinsicH1 data domain hdomainCompact) : localGraph function ∈ H01 region := by
    refine UniformSpace.Completion.induction_on function ?_ ?_
    · have hclosed : IsClosed (H01 region : Set (H1amb region)) := by
        exact Submodule.isClosed_topologicalClosure _
      exact hclosed.preimage localGraph.continuous
    · intro generator
      rw [hcoe]
      let scalar := EnergyGenerator.toSmooth data hdomainCompact generator
      have hwhole := localizedCoordinate_isTestFn chart cutoff hcutoff hsupport hsource scalar
      have hlocal := localizedCoordinate_isTestFn_of_domain_side chart cutoff hcutoff hsupport hsource
        region hside scalar
      change restrictAmbientH1 region hwhole.testGraph ∈ H01 region
      rw [restrictAmbientH1_testGraph hregion hwhole hlocal]
      exact testGraph_mem_H01 hlocal
  refine ⟨localGraph, hcoe, hdirichlet, fun function direction =>
    hasWeakDeriv_extendL2_of_mem_H01 hregion direction (hdirichlet function), ?_⟩
  intro generator
  rw [hcoe]
  have hvalue := interiorGeneratorGraph_value_ae chart cutoff hcutoff hsupport hsource
    (EnergyGenerator.toSmooth data hdomainCompact generator)
  have hvalueVolume : (rawGraph (EnergyGenerator.toSmooth data hdomainCompact generator) 0 :
      SpatialPoint → ℝ) =ᵐ[volume]
        zeroExtendedScalar chart
          (localizedScalar cutoff (EnergyGenerator.toSmooth data hdomainCompact generator)) := by
    simpa only [Measure.restrict_univ] using hvalue
  exact (restrictAmbientH1_ae region hregion _ 0).trans (ae_restrict_of_ae hvalueVolume)

theorem exists_localized_H01_map_on_coordinate_domain
    {domain : Set M} (data : SmoothInitialData M) (hopen : IsOpen domain)
    (hdomainCompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff) (hsupport : HasCompactSupport cutoff)
    (hsource : tsupport cutoff ⊆ chart.chart.source)
    (compact : Set SpatialPoint) (hcompact : IsCompact compact) (hnonempty : compact.Nonempty)
    (htarget : compact ⊆ chart.chart.target) (hcoordinateSupport : chart.chart '' tsupport cutoff ⊆ compact)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm compact)
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict compact) ≤ measureBound • data.volume) :
    let region := chart.chart.target ∩ chart.chart.symm ⁻¹' domain
    ∃ localGraph : IntrinsicH1 data domain hdomainCompact →L[ℝ] H1amb region,
      (∀ generator : EnergyGenerator data domain hdomainCompact,
        localGraph generator = restrictAmbientH1 region
          (interiorGeneratorGraph chart cutoff hcutoff hsupport hsource
            (EnergyGenerator.toSmooth data hdomainCompact generator))) ∧
      (∀ function, localGraph function ∈ H01 region) ∧
      (∀ function (direction : SpatialIndex), HasWeakDeriv direction
        (extendL2 (chart.chart.symm.isOpen_inter_preimage hopen).measurableSet (localGraph function 0))
        (extendL2 (chart.chart.symm.isOpen_inter_preimage hopen).measurableSet
          (localGraph function direction.succ))) ∧
      ∀ generator : EnergyGenerator data domain hdomainCompact,
        (localGraph generator 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
          zeroExtendedScalar chart
            (localizedScalar cutoff (EnergyGenerator.toSmooth data hdomainCompact generator)) := by
  dsimp only
  apply exists_localized_H01_map data hdomainCompact chart cutoff hcutoff hsupport hsource
    (chart.chart.target ∩ chart.chart.symm ⁻¹' domain)
    (chart.chart.symm.isOpen_inter_preimage hopen)
    _ compact hcompact hnonempty htarget hcoordinateSupport inverse hinverse hinverseEq
    measureBound hmeasureBound hdomination
  intro point hpoint
  refine ⟨chart.chart.map_source (hsource hpoint.2), ?_⟩
  change chart.chart.symm (chart.chart point) ∈ domain
  rw [chart.chart.left_inv (hsource hpoint.2)]
  exact hpoint.1

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
