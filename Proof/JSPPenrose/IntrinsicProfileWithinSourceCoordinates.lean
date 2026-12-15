module

public import JSPPenrose.IntrinsicProfileSourceCoordinate
public import JSPPenrose.IntrinsicProfileFiniteSource

/-! The completed C1-prescribed profile source in an interior coordinate region. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace ENNReal
open EllipticPdes.Sobolev CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance profileWithinSourceMeasurableSpace : MeasurableSpace M := borel M
local instance profileWithinSourceBorelSpace : BorelSpace M := ⟨rfl⟩

theorem profileSourceWithin_coordinate_ae_on_open
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {domain : Set M} (hcompact : IsCompact (closure domain))
    (prescribedRegion : Set M) (hprescribedRegion : UniqueMDiffOn (𝓡∂ 3) prescribedRegion)
    (hdomain : closure domain ⊆ prescribedRegion)
    (hdomainInterior : domain ⊆ interior prescribedRegion)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ)
    (hprescribed : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed prescribedRegion)
    (region : Set SpatialPoint) (hopen : IsOpen region)
    (htarget : region ⊆ chart.chart.target)
    (hinside : chart.chart.symm '' region ⊆ domain)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm region)
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict region) ≤ measureBound • data.volume)
    (localGraph : ManifoldMixedGraph.IntrinsicH1 data domain hcompact →L[ℝ] H1amb region)
    (hgraph : ∀ function, localGraph function ∈ W12 region)
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict region]
        (ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm)
    (function : ManifoldMixedGraph.IntrinsicH1 data domain hcompact) :
    (fun point => ManifoldMixedGraph.IntrinsicH1.profileSourceWithin data hcompact prescribedRegion hprescribedRegion hdomain scale hscale prescribed hprescribed function
      (chart.chart.symm point)) =ᵐ[volume.restrict region] fun point =>
        chart.profileCoordinateSource data scale hscale prescribed point
          (ManifoldMixedGraph.coordinateGradientMap region (localGraph function) point) := by
  classical
  let gradientMap := (ManifoldMixedGraph.coordinateGradientMap region).comp localGraph
  let sourceMap := fun value : ManifoldMixedGraph.IntrinsicH1 data domain hcompact =>
    ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination
      (ManifoldMixedGraph.IntrinsicH1.profileSourceWithin data hcompact prescribedRegion hprescribedRegion hdomain scale hscale prescribed hprescribed value)
  have hsourceContinuous : Continuous sourceMap :=
    (ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination).continuous.comp
      (ManifoldMixedGraph.IntrinsicH1.profileSourceWithin_continuous data hcompact prescribedRegion hprescribedRegion hdomain scale hscale prescribed hprescribed)
  have hclosed : IsClosed {value : ManifoldMixedGraph.IntrinsicH1 data domain hcompact |
      (sourceMap value : SpatialPoint → ℝ) =ᵐ[volume.restrict region] fun point =>
        chart.profileCoordinateSource data scale hscale prescribed point (gradientMap value point)} := by
    apply IsSeqClosed.isClosed
    intro sequence limit hsequence hlimit
    have hgradientLimit : Tendsto (fun index => gradientMap (sequence index)) atTop
        (𝓝 (gradientMap limit)) := (gradientMap.continuous.tendsto limit).comp hlimit
    obtain ⟨indices, hindices, hgradientAE⟩ :=
      (tendstoInMeasure_of_tendsto_Lp hgradientLimit).exists_seq_tendsto_ae
    have hsourceLimit : Tendsto (fun index => sourceMap (sequence (indices index))) atTop
        (𝓝 (sourceMap limit)) :=
      (hsourceContinuous.tendsto limit).comp (hlimit.comp hindices.tendsto_atTop)
    obtain ⟨further, hfurther, hsourceAE⟩ :=
      (tendstoInMeasure_of_tendsto_Lp hsourceLimit).exists_seq_tendsto_ae
    have hidentities : ∀ᵐ point ∂volume.restrict region, ∀ index : ℕ,
        sourceMap (sequence (indices (further index))) point =
          chart.profileCoordinateSource data scale hscale prescribed point
            (gradientMap (sequence (indices (further index))) point) :=
      ae_all_iff.mpr (fun index => hsequence (indices (further index)))
    filter_upwards [hgradientAE, hsourceAE, hidentities,
      ae_restrict_mem hopen.measurableSet] with point hgradientPoint hsourcePoint hidentity hpoint
    have hformulaLimit :=
      ((chart.profileCoordinateSource_continuous data scale hscale prescribed point).tendsto
        (gradientMap limit point)).comp (hgradientPoint.comp hfurther.tendsto_atTop)
    exact tendsto_nhds_unique hsourcePoint
      (hformulaLimit.congr (fun index => (hidentity index).symm))
  have hidentity : (sourceMap function : SpatialPoint → ℝ) =ᵐ[volume.restrict region] fun point =>
      chart.profileCoordinateSource data scale hscale prescribed point (gradientMap function point) := by
    refine UniformSpace.Completion.induction_on function hclosed ?_
    intro generator
    let scalar : M → ℝ := ManifoldMixedGraph.EnergyGenerator.toSmooth data hcompact generator
    have hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar :=
      (ManifoldMixedGraph.EnergyGenerator.toSmooth data hcompact generator).property.1
    have hquasi : QuasiMeasurePreserving inverse (volume.restrict region) data.volume :=
      ⟨hinverse.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdomination⟩
    have hpullvalue := hquasi.ae_eq_comp
      (ManifoldMixedGraph.EnergyGenerator.valueLp_ae data hcompact generator)
    have hlocalValue := hvalue (generator : ManifoldMixedGraph.IntrinsicH1 data domain hcompact)
    rw [ManifoldMixedGraph.IntrinsicH1.valueMap_coe] at hlocalValue
    have hscalarValue : (localGraph (generator : ManifoldMixedGraph.IntrinsicH1 data domain hcompact) 0 :
        SpatialPoint → ℝ) =ᵐ[volume.restrict region] scalar ∘ chart.chart.symm := by
      filter_upwards [hlocalValue, hpullvalue, ae_restrict_mem hopen.measurableSet]
        with point hlocal hglobal hpoint
      rw [hlocal]
      change ManifoldMixedGraph.EnergyGenerator.valueLp data hcompact generator (chart.chart.symm point) = _
      have hglobal' : ManifoldMixedGraph.EnergyGenerator.valueLp data hcompact generator (inverse point) =
          scalar (inverse point) := hglobal
      rwa [hinverseEq hpoint] at hglobal'
    have hcoordinate : ContDiffOn ℝ 1 (scalar ∘ chart.chart.symm) region := by
      intro point hpoint
      exact ((chart.scalar_contDiffAt scalar hscalar (htarget hpoint)).of_le
        (by norm_num : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))).contDiffWithinAt
    have hpartials := ManifoldMixedGraph.coordinate_partials_eq_of_mem_W12 hopen
      (localGraph (generator : ManifoldMixedGraph.IntrinsicH1 data domain hcompact)) (hgraph _) _
      hcoordinate hscalarValue
    have hgradient : (gradientMap (generator : ManifoldMixedGraph.IntrinsicH1 data domain hcompact) :
        SpatialPoint → SpatialPoint) =ᵐ[volume.restrict region] gradient (scalar ∘ chart.chart.symm) := by
      filter_upwards [ManifoldMixedGraph.coordinateGradientMap_ae region
        (localGraph (generator : ManifoldMixedGraph.IntrinsicH1 data domain hcompact)),
        ae_all_iff.mpr hpartials] with point hvector hpartial
      change ManifoldMixedGraph.coordinateGradientMap region
        (localGraph (generator : ManifoldMixedGraph.IntrinsicH1 data domain hcompact)) point = _
      rw [hvector]
      ext direction
      exact (hpartial direction).trans (gradient_coordinate_apply _ _ direction).symm
    have hsource : (sourceMap (generator : ManifoldMixedGraph.IntrinsicH1 data domain hcompact) :
        SpatialPoint → ℝ) =ᵐ[volume.restrict region] fun point =>
          ManifoldMixedGraph.EnergyGenerator.profileSourceWithin data hcompact prescribedRegion hprescribedRegion hdomain scale hscale prescribed hprescribed generator (inverse point) := by
      dsimp only [sourceMap]
      rw [ManifoldMixedGraph.IntrinsicH1.profileSourceWithin_coe]
      exact ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound hdomination _
    have hgeneratorSource := hquasi.ae_eq_comp
      (ManifoldMixedGraph.EnergyGenerator.profileSourceWithin_ae data hcompact prescribedRegion hprescribedRegion hdomain scale hscale prescribed hprescribed generator)
    filter_upwards [hsource, hgeneratorSource, hgradient, ae_restrict_mem hopen.measurableSet]
      with point hsourcePoint hgeneratorPoint hgradientPoint hpoint
    have hinsidePoint : chart.chart.symm point ∈ closure domain :=
      subset_closure (hinside (mem_image_of_mem _ hpoint))
    change ManifoldMixedGraph.EnergyGenerator.profileSourceWithin data hcompact prescribedRegion hprescribedRegion hdomain scale hscale prescribed hprescribed generator (inverse point) =
      (closure domain).indicator
        (data.profileFiniteSourceField prescribedRegion scale hscale prescribed scalar)
        (inverse point) at hgeneratorPoint
    rw [hinverseEq hpoint] at hsourcePoint hgeneratorPoint
    rw [hsourcePoint, hgeneratorPoint, indicator_of_mem hinsidePoint, hgradientPoint]
    have hprescribedPoint : chart.chart.symm point ∈ interior prescribedRegion :=
      hdomainInterior (hinside (mem_image_of_mem _ hpoint))
    have hfields : data.profileFiniteSourceField prescribedRegion scale hscale prescribed scalar
        (chart.chart.symm point) = data.profileSourceField scale hscale prescribed scalar
          (chart.chart.symm point) := by
      unfold SmoothInitialData.profileFiniteSourceField SmoothInitialData.profileSourceField
      rw [data.gradientWithin_eq_gradient_of_mem_interior prescribedRegion prescribed hprescribedPoint]
    rw [hfields]
    exact chart.profileSourceField_eq_coordinate data scale hscale prescribed scalar (htarget hpoint)
      (((hprescribed _ (interior_subset hprescribedPoint)).contMDiffAt
        (mem_interior_iff_mem_nhds.mp hprescribedPoint)).mdifferentiableAt one_ne_zero)
      (hscalar.mdifferentiableAt (by simp))

  have hpullback := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound
    hdomination (ManifoldMixedGraph.IntrinsicH1.profileSourceWithin data hcompact prescribedRegion hprescribedRegion hdomain scale hscale prescribed hprescribed function)
  filter_upwards [hidentity, hpullback, ae_restrict_mem hopen.measurableSet]
    with point hidentityPoint hpullbackPoint hpoint
  change sourceMap function point = _ at hpullbackPoint
  rw [hinverseEq hpoint] at hpullbackPoint
  exact hpullbackPoint.symm.trans hidentityPoint

end

end JSPPenrose.SmoothCoordinateChart
