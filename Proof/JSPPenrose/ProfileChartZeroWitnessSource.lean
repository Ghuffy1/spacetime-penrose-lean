module

public import JSPPenrose.ProfileC1ChartCoefficients
public import JSPPenrose.BoundedProfileWithinChartForcing
public import JSPPenrose.IntrinsicProfileWithinOpenEquation
public import JSPPenrose.ZeroDirichletWitnessFromUpper
public import JSPPenrose.IntrinsicProfileWithinSourceCoordinates
public import JSPPenrose.LocalW12Restriction

/-! The odd solution and its actual forcing on a flattened Dirichlet chart. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold Topology ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open NeumannReflection NonlinearEvans CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance retainedChartProfileMeasurableSpace : MeasurableSpace M := borel M
local instance retainedChartProfileBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_chart_zero_witness_with_source
    (data : SmoothInitialData M) {domain : Set M} (hopen : IsOpen domain)
    (hcompact : IsCompact (closure domain))
    (prescribedRegion : Set M) (hprescribedRegion : UniqueMDiffOn (𝓡∂ 3) prescribedRegion)
    (hdomainRegion : closure domain ⊆ prescribedRegion)
    (hdomainInterior : domain ⊆ interior prescribedRegion)
    (chart : SmoothCoordinateChart M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall (0 : SpatialPoint) radius ⊆ chart.chart.target)
    (hinside : chart.chart.symm '' openUpperHalfBall (0 : SpatialIndex) 0 radius ⊆ domain)
    (hmixed : ∀ row column, ¬(row = (0 : SpatialIndex) ↔ column = 0) →
      ∀ point ∈ closedBall (0 : SpatialPoint) radius, point (0 : SpatialIndex) = 0 →
        (chart.metricInCoordinates data point)⁻¹ row column = 0)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (openUpperHalfBall (0 : SpatialIndex) 0 radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (openUpperHalfBall (0 : SpatialIndex) 0 radius)) ≤
      measureBound • data.volume)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
      H1amb (openUpperHalfBall (0 : SpatialIndex) 0 radius))
    (hgraph : ∀ function, localGraph function ∈ H01 (openUpperHalfBall (0 : SpatialIndex) 0 radius))
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall (0 : SpatialIndex) 0 (radius / 4))]
        (valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ)
    (hprescribed : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed)
    (capillarity : ℝ)
    (function : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      profileFluxFunctional data hcompact scale hscale prescribed hprescribed.continuous function test +
        capillarity * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
          inner ℝ (profileSourceWithin data hcompact prescribedRegion hprescribedRegion hdomainRegion
            scale hscale prescribed hprescribed.contMDiffOn function)
            (valueMap data hcompact test))
    (heightBound : ℝ) (hheightBound : 0 ≤ heightBound)
    (hheight : ∀ᵐ point ∂data.volume, |valueMap data hcompact function point| ≤ heightBound)
    (slopeBound : ℝ) (hslopeBound : 0 ≤ slopeBound)
    (hgradientBound : ∀ᵐ point ∂volume.restrict (openUpperHalfBall (0 : SpatialIndex) 0 radius),
      ‖vectorOfClasses (fun index => localGraph function index.succ) point‖ ≤ slopeBound) :

    ∃ (matrix : TensorField) (density prescribedExtension : SpatialPoint → ℝ) (B : ℝ),
      ∃ witness : ZeroDirichletProfileC1Witness 0 0 radius (radius / 4) scale hscale
        matrix density prescribedExtension (localGraph function) B slopeBound,
      (∀ point, 0 ≤ point (0 : SpatialIndex) → (matrix point).PosDef) ∧
      (∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
        matrix point = (chart.metricInCoordinates data point)⁻¹ ∧
        density point = chart.volumeDensity data point ∧ prescribedExtension point = prescribed (chart.chart.symm point)) ∧
      (witness.upper_forcing : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (openUpperHalfBall 0 0 (radius / 4 / 8))]
        fun point => density point * (chart.profileCoordinateSource data scale hscale prescribed point
          (gradient witness.representative point) - capillarity * witness.representative point) := by
  let outer := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) radius
  let innerRegion := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) (radius / 4)
  have houterOpen : IsOpen outer := isOpen_openUpperHalfBall 0 0 radius
  have hinnerOpen : IsOpen innerRegion := isOpen_openUpperHalfBall 0 0 (radius / 4)
  have hsubset : innerRegion ⊆ outer := inter_subset_inter_left _ (ball_subset_ball (by linarith))
  let innerGraph := (localGraphRestriction houterOpen.measurableSet innerRegion).comp localGraph
  have hinnerGraph (value : IntrinsicH1 data domain hcompact) : innerGraph value ∈ W12 innerRegion :=
    localGraphRestriction_mem_W12 houterOpen.measurableSet hinnerOpen.measurableSet hsubset
      (localGraph value) (H01_le_W12 _ (hgraph value))
  have hinnerValue (value : IntrinsicH1 data domain hcompact) :
      (innerGraph value 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict innerRegion]
        (valueMap data hcompact value : M → ℝ) ∘ chart.chart.symm :=
    (localGraphRestriction_ae houterOpen.measurableSet hinnerOpen.measurableSet hsubset
      (localGraph value) 0).trans (hvalue value)
  have hinverseInner : EqOn inverse chart.chart.symm innerRegion := fun point hp => hinverseEq (hsubset hp)
  have hmeasureInner : Measure.map inverse (volume.restrict innerRegion) ≤ measureBound • data.volume :=
    (Measure.map_mono (Measure.restrict_mono_set volume hsubset) hinverse).trans hdomination
  have hquasi : QuasiMeasurePreserving inverse (volume.restrict innerRegion) data.volume :=
    ⟨hinverse.aemeasurable, Measure.absolutelyContinuous_of_le_smul hmeasureInner⟩
  have hinnerHeight : ∀ᵐ point ∂volume.restrict innerRegion, |innerGraph function 0 point| ≤ heightBound := by
    filter_upwards [hinnerValue function, hquasi.ae hheight, ae_restrict_mem hinnerOpen.measurableSet]
      with point hvalueAt hheightAt hp
    rw [hvalueAt]
    have hbound : |valueMap data hcompact function (inverse point)| ≤ heightBound := hheightAt
    rwa [hinverseInner hp] at hbound
  obtain ⟨matrix, density, prescribedExtension, hagreement, hdensityContinuous, _hprescribedContinuous,
      ellipticity, hellipticity, densityLower, hdensityLower, densityUpper, hdensityUpper,
      matrixBound, hmatrixBound, matrixLip, hmatrixLip, densityLip, hdensityLip, prescribedLip,
      hprescribedLip, hpositive, hcoercive, hentries, hmatrixDistance, hmatrixMixed,
      hdensityBounds, hdensityDistance, hprescribedDistance⟩ :=
    chart.exists_C1_profile_dirichlet_coefficients data radius hradius htarget hmixed prescribed hprescribed
  have hagree : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      matrix point = (chart.metricInCoordinates data point)⁻¹ ∧
      density point = chart.volumeDensity data point ∧ prescribedExtension point = prescribed (chart.chart.symm point) :=
    hagreement
  obtain ⟨sourceBound, hsourceBound, hforcing⟩ := exists_bounded_profileWithin_chart_forcing
    data hcompact prescribedRegion hprescribedRegion hdomainRegion innerRegion hinnerOpen.measurableSet chart.chart.symm inverse hinverse hinverseInner
    measureBound hmeasureBound hmeasureInner density hdensityContinuous densityUpper hdensityUpper
    (fun point => (hdensityBounds point).2) innerGraph scale hscale prescribed hprescribed.contMDiffOn
    capillarity heightBound hheightBound
  obtain ⟨forcing, hforcingValue, hforcingBound⟩ := hforcing function hinnerHeight
  have hinsideInner : chart.chart.symm '' innerRegion ⊆ domain := by
    rintro _ ⟨point, hp, rfl⟩
    exact hinside (mem_image_of_mem _ (hsubset hp))
  have htargetInner : innerRegion ⊆ chart.chart.target :=
    hsubset.trans (inter_subset_left.trans (ball_subset_closedBall.trans htarget))
  obtain ⟨vectorLip, hvectorLip, spatialLip, hspatialLip, hmatrixContinuous, hdensityEven,
      hprescribedEven, hfluxContinuous, hzero, hlipschitz, hspatial⟩ :=
    exists_zero_dirichlet_reflected_profile_bounds 0 scale hscale matrix density prescribedExtension
      ellipticity densityLower densityUpper matrixBound matrixLip densityLip prescribedLip
      hellipticity hdensityLower hdensityUpper hmatrixBound hmatrixLip hdensityLip hprescribedLip
      hpositive hcoercive hentries hmatrixDistance hmatrixMixed
      (fun point _ => (hdensityBounds point).1) (fun point _ => (hdensityBounds point).2)
      (fun first _ second _ => hdensityDistance first second)
      (fun first _ second _ => hprescribedDistance first second)
  let flux := dirichletReflectedProfileFlux 0 scale hscale matrix density prescribedExtension 0
  let vector := coordinateGradientMap innerRegion (innerGraph function)
  have hfluxMeasurable : AEStronglyMeasurable (fun point => flux point (vector point))
      (volume.restrict innerRegion) :=
    (hfluxContinuous.measurable.comp
      (measurable_id.prodMk (Lp.stronglyMeasurable vector).measurable)).aestronglyMeasurable
  have hfluxLp : MemLp (fun point => flux point (vector point)) 2 (volume.restrict innerRegion) := by
    apply (Lp.memLp vector).of_le_mul (c := vectorLip) hfluxMeasurable
    exact Eventually.of_forall fun point => by
      simpa only [hzero, sub_zero] using hlipschitz point (vector point) 0
  have hfluxAE : (fun point => flux point (vector point)) =ᵐ[volume.restrict innerRegion]
      fun point => metricViscousProfileFlux scale hscale
        (fun other => positiveMatrixFrame ((chart.metricInCoordinates data other)⁻¹))
        (chart.volumeDensity data) (prescribed ∘ chart.chart.symm) 0 point (vector point) := by
    filter_upwards [ae_restrict_mem hinnerOpen.measurableSet] with point hp
    obtain ⟨hmat, hden, hpre⟩ := hagree point ⟨ball_subset_closedBall (hsubset hp).1, (le_of_lt (show (0 : ℝ) < point (0 : SpatialIndex) from hp.2))⟩
    have hm : reflectedMatrix (0 : SpatialIndex) matrix point = matrix point := by
      ext i j
      exact signedExtension_of_nonneg 0 _ _ (le_of_lt (show (0 : ℝ) < point 0 from hp.2))
    simp only [flux, dirichletReflectedProfileFlux, metricViscousProfileFlux, metricProfileFlux, hm,
      evenExtension, reflectedMatrix, signedExtension_of_nonneg (0 : SpatialIndex) _ _ (le_of_lt (show (0 : ℝ) < point (0 : SpatialIndex) from hp.2)),
      hmat, hden, hpre, Function.comp_apply]
  have hdensityBound : ∀ᵐ point ∂volume.restrict innerRegion,
      ‖chart.volumeDensity data point‖ ≤ densityUpper := by
    filter_upwards [ae_restrict_mem hinnerOpen.measurableSet] with point hp
    rw [← (hagree point ⟨ball_subset_closedBall (hsubset hp).1, (le_of_lt (show (0 : ℝ) < point (0 : SpatialIndex) from hp.2))⟩).2.1, Real.norm_eq_abs]
    exact (hdensityBounds point).2
  have hweak := profileWithin_weak_equation_on_open data hcompact prescribedRegion hprescribedRegion
    hdomainRegion hdomainInterior chart hinterior innerRegion hinnerOpen htargetInner hinsideInner
    inverse hinverse hinverseInner measureBound hmeasureBound hmeasureInner innerGraph hinnerGraph
    hinnerValue scale hscale prescribed hprescribed.contMDiffOn hprescribed.continuous 0 capillarity
    densityUpper hdensityBound function ((memLp_congr_ae hfluxAE).mp hfluxLp) (by
      intro test
      simpa only [zero_mul, add_zero] using hequation test)
  have hgradient : (fun point => vectorOfClasses (fun row => localGraph function row.succ) point)
      =ᵐ[volume.restrict innerRegion] coordinateGradientMap innerRegion (innerGraph function) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubset
      (vectorOfClasses_ae (fun row => localGraph function row.succ)),
      ae_all_iff.mpr (fun row : SpatialIndex => localGraphRestriction_ae houterOpen.measurableSet hinnerOpen.measurableSet
        hsubset (localGraph function) row.succ), coordinateGradientMap_ae innerRegion (innerGraph function)]
      with point hvector hrestrict hcoordinate
    rw [hvector, hcoordinate]
    apply WithLp.ofLp_injective
    funext row
    exact (hrestrict row).symm
  have htransferred (test : SpatialPoint → ℝ) (htest : IsTestFn innerRegion test) :
      (∫ point in innerRegion, inner ℝ (metricViscousProfileFlux scale hscale
        (fun point => positiveMatrixFrame (matrix point)) density prescribedExtension 0 point
          (vectorOfClasses (fun row => localGraph function row.succ) point)) (gradient test point)) =
        ∫ point in innerRegion, forcing point * test point := by
    calc
      _ = ∫ point in innerRegion, inner ℝ (metricViscousProfileFlux scale hscale
          (fun other => positiveMatrixFrame ((chart.metricInCoordinates data other)⁻¹))
          (chart.volumeDensity data) (prescribed ∘ chart.chart.symm) 0 point
          (coordinateGradientMap innerRegion (innerGraph function) point)) (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [hgradient, ae_restrict_mem hinnerOpen.measurableSet] with point hg hp
        obtain ⟨hmatrix, hdensity, hprescribedAt⟩ := hagree point
          ⟨ball_subset_closedBall (hsubset hp).1, (le_of_lt (show (0 : ℝ) < point (0 : SpatialIndex) from hp.2))⟩
        simp only [metricViscousProfileFlux,
          hmatrix, hdensity, hprescribedAt, hg, Function.comp_apply]
      _ = ∫ point in innerRegion, chart.volumeDensity data point *
          (profileSourceWithin data hcompact prescribedRegion hprescribedRegion hdomainRegion
            scale hscale prescribed hprescribed.contMDiffOn function (chart.chart.symm point) -
            capillarity * innerGraph function 0 point) * test point := hweak test htest
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hforcingValue, ae_restrict_mem hinnerOpen.measurableSet] with point hf hp
        rw [hf, (hagree point ⟨ball_subset_closedBall (hsubset hp).1, (le_of_lt (show (0 : ℝ) < point (0 : SpatialIndex) from hp.2))⟩).2.1]

  obtain ⟨witness, hforce⟩ := exists_zero_witness_of_upper_coefficients 0 0 (by simp)
      radius (radius / 4) (by positivity) (by linarith) scale hscale matrix density prescribedExtension
      ellipticity densityLower densityUpper matrixBound matrixLip densityLip prescribedLip slopeBound
      hellipticity hdensityLower hdensityUpper hmatrixBound hmatrixLip hdensityLip hprescribedLip hslopeBound
      hpositive hcoercive hentries hmatrixDistance hmatrixMixed
      (fun point _ => (hdensityBounds point).1) (fun point _ => (hdensityBounds point).2)
      (fun first _ second _ => hdensityDistance first second)
      (fun first _ second _ => hprescribedDistance first second) (localGraph function) (hgraph function)
      hgradientBound forcing (densityUpper * (sourceBound + |capillarity| * heightBound))
      (by positivity) hforcingBound htransferred

  refine ⟨matrix, density, prescribedExtension, _, witness, hpositive, hagree, ?_⟩
  have hsource := chart.profileSourceWithin_coordinate_ae_on_open data hcompact prescribedRegion
    hprescribedRegion hdomainRegion hdomainInterior scale hscale prescribed hprescribed.contMDiffOn
    innerRegion hinnerOpen htargetInner hinsideInner inverse hinverse hinverseInner measureBound
    hmeasureBound hmeasureInner innerGraph hinnerGraph hinnerValue function
  let small := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) (radius / 4 / 8)
  have hsmall : small ⊆ innerRegion :=
    inter_subset_inter_left _ (ball_subset_ball (by linarith))
  have hvalueRestrict := localGraphRestriction_ae houterOpen.measurableSet hinnerOpen.measurableSet
    hsubset (localGraph function) 0
  have hvector := ae_restrict_of_ae_restrict_of_subset (hsmall.trans hsubset)
    (vectorOfClasses_ae (fun i => localGraph function i.succ))
  rw [hforce]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsmall hforcingValue,
    ae_restrict_of_ae_restrict_of_subset hsmall hsource,
    ae_restrict_of_ae_restrict_of_subset hsmall hgradient,
    ae_restrict_of_ae_restrict_of_subset hsmall hvalueRestrict,
    hvector, witness.representative_upper_value,
    ae_all_iff.mpr witness.representative_upper_derivative]
    with point hf hs hg hv hvec hrep hpartial
  have hg' : coordinateGradientMap innerRegion (innerGraph function) point =
      gradient witness.representative point := by
    rw [← hg, hvec]
    ext direction
    exact (hpartial direction).symm.trans
      (gradient_coordinate_apply witness.representative point direction).symm
  change innerGraph function 0 point = localGraph function 0 point at hv
  rw [hf, hs, hg', hv, hrep]

end
end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
