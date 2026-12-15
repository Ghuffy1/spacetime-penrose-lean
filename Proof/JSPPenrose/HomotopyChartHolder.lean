import JSPPenrose.UniformProfileBoundaryCoefficients
import JSPPenrose.ScalarPathSource
import JSPPenrose.BoundedCoordinateForcing
import JSPPenrose.UniformDirichletWitnessHolder
import JSPPenrose.UniformDirichletProfileStructure
import JSPPenrose.ChartProfileC1Flux
import JSPPenrose.IntrinsicProfileWithinOpenEquation
import JSPPenrose.ZeroDirichletProfileC1
import JSPPenrose.LocalW12Restriction

/-! Orthogonal chart data retain coefficient agreement and a common derivative modulus. -/



set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section
set_option maxHeartbeats 2300000

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold Topology ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open NeumannReflection NonlinearEvans CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance retainedChartHolderMeasurableSpace : MeasurableSpace M := borel M
local instance retainedChartHolderBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_homotopy_chart_holder_family
    (data : SmoothInitialData M) {domain : Set M} (_hopen : IsOpen domain)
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
    (hclosedInside : chart.chart.symm ''
      (closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace (0 : SpatialIndex)) ⊆ prescribedRegion)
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
    (scale : ℝ) (hscale : 0 < scale) (capillarity : ℝ)
    (valueBound gradientBound heightBound slopeBound : ℝ)
    (hvalueBound : 0 ≤ valueBound) (hgradientBound : 0 ≤ gradientBound)
    (hheightBound : 0 ≤ heightBound) (hslopeBound : 0 ≤ slopeBound) :
    ∃ matrix : TensorField, ∃ density : SpatialPoint → ℝ,
      (∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
        matrix point = (chart.metricInCoordinates data point)⁻¹ ∧
        density point = chart.volumeDensity data point) ∧
      Continuous density ∧
      (∀ point, 0 ≤ point (0 : SpatialIndex) → (matrix point).PosDef) ∧
      (∀ point, 0 < density point) ∧
      (∀ row column, ¬(row = (0 : SpatialIndex) ↔ column = 0) → matrix 0 row column = 0) ∧
      ∃ matrixLip ≥ (0 : ℝ),
        (∀ row column, ∀ first, 0 ≤ first (0 : SpatialIndex) →
          ∀ second, 0 ≤ second (0 : SpatialIndex) →
            |matrix first row column - matrix second row column| ≤ matrixLip * ‖first - second‖) ∧
      ∃ sourceBound ≥ (0 : ℝ), ∃ spatialBound ≥ (0 : ℝ),
      ∃ prescribedLip ≥ (0 : ℝ),
      ∃ exponent > (0 : ℝ), ∃ componentConstant ≥ (0 : ℝ),
      ∀ (s : ℝ) (prescribed : M → ℝ) (hprescribed : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed),
        (∀ point ∈ prescribedRegion, |prescribed point| ≤ valueBound) →
        (∀ point ∈ prescribedRegion,
          data.tangentNorm point (data.gradientWithin prescribedRegion prescribed point) ≤ gradientBound) →
      ∃ prescribedExtension : SpatialPoint → ℝ,
        Continuous prescribedExtension ∧ (∀ point, |prescribedExtension point| ≤ valueBound) ∧
        (∀ point ∈ closedBall (0 : SpatialPoint) (radius / 2) ∩ closedUpperHalfSpace (0 : SpatialIndex),
          prescribedExtension point = prescribed (chart.chart.symm point)) ∧
        (∀ first second, |prescribedExtension first - prescribedExtension second| ≤
          prescribedLip * ‖first - second‖) ∧
        ContDiffOn ℝ 1
          (fun pair : SpatialPoint × SpatialPoint => metricViscousProfileFlux scale hscale
            (fun point => positiveMatrixFrame (matrix point)) density prescribedExtension 0 pair.1 pair.2)
          (openUpperHalfBall (0 : SpatialIndex) 0 (radius / 4) ×ˢ (univ : Set SpatialPoint)) ∧
      ∀ function : IntrinsicH1 data domain hcompact,
        (∀ test : IntrinsicH1 data domain hcompact,
          profileFluxFunctional data hcompact scale hscale prescribed hprescribed.continuous function test +
            capillarity * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
              inner ℝ (profileSourceWithin (ProfileHomotopy.dataAt data s) hcompact prescribedRegion hprescribedRegion hdomainRegion
                scale hscale prescribed hprescribed.contMDiffOn function) (valueMap data hcompact test)) →
        (∀ᵐ point ∂data.volume, |valueMap data hcompact function point| ≤ heightBound) →
        (∀ᵐ point ∂volume.restrict (openUpperHalfBall (0 : SpatialIndex) 0 radius),
          ‖vectorOfClasses (fun index => localGraph function index.succ) point‖ ≤ slopeBound) →
      ∃ witness : ZeroDirichletProfileC1Witness (0 : SpatialIndex) 0 radius (radius / 4)
          scale hscale matrix density prescribedExtension (localGraph function) sourceBound slopeBound,
        witness.spatialLip ≤ spatialBound ∧
        ((witness.upper_forcing : SpatialPoint → ℝ) =ᵐ[volume.restrict
          (openUpperHalfBall (0 : SpatialIndex) 0 (radius / 4))]
          (fun point => chart.volumeDensity data point *
            (profileSourceWithin (ProfileHomotopy.dataAt data s) hcompact prescribedRegion hprescribedRegion hdomainRegion
              scale hscale prescribed hprescribed.contMDiffOn function (chart.chart.symm point) -
                capillarity * localGraph function 0 point))) ∧
        (witness.representative =ᵐ[volume.restrict
          (openUpperHalfBall (0 : SpatialIndex) 0 (radius / 32))] localGraph function 0) ∧
        (∀ direction, partialD direction witness.representative =ᵐ[volume.restrict
          (openUpperHalfBall (0 : SpatialIndex) 0 (radius / 32))] localGraph function direction.succ) ∧
        ∀ direction, ∀ first ∈ ball (0 : SpatialPoint) (radius / 128),
          ∀ second ∈ ball (0 : SpatialPoint) (radius / 128),
            |partialD direction witness.representative second -
              partialD direction witness.representative first| ≤
                componentConstant * dist second first ^ exponent := by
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
  obtain ⟨matrix, density, hagreement, hdensityContinuous,
    ellipticity, hellipticity, densityLower, hdensityLower, densityUpper, hdensityUpper,
    matrixBound, hmatrixBound, matrixLip, hmatrixLip, densityLip, hdensityLip,
    prescribedLip, hprescribedLip, hpositive, hcoercive, hentries, hmatrixDistance, hmatrixMixed,
    hdensityBounds, hdensityDistance, hprescribedExtension⟩ :=
      chart.exists_uniform_profile_dirichlet_coefficients data prescribedRegion radius hradius htarget hmixed
        hclosedInside (fun point hp => hdomainInterior (hinside hp)) valueBound gradientBound hgradientBound
  obtain ⟨sourceBound, hsourceBound, hsource⟩ := uniform_homotopy_source_ae_bound
    data hcompact prescribedRegion hprescribedRegion hdomainRegion scale hscale gradientBound hgradientBound
  let forcingBound := densityUpper * (sourceBound + |capillarity| * heightBound)
  have hforcingBound : 0 ≤ forcingBound := by dsimp only [forcingBound]; positivity
  obtain ⟨_monotonicity, _hmonotonicity, _tailVectorLip, _htailVectorLip,
    spatialBound, hspatialBound, htailStructure⟩ :=
    exists_uniform_dirichlet_profile_tail_bounds 0 scale hscale valueBound
      (slopeBound + 1) ellipticity densityLower densityUpper matrixBound matrixLip
      densityLip prescribedLip hvalueBound (by positivity) hellipticity hdensityLower
      hdensityUpper hmatrixBound hmatrixLip hdensityLip hprescribedLip
  obtain ⟨exponent, hexponent, componentConstant, hcomponentConstant, hholder⟩ :=
    exists_uniform_dirichlet_witness_holder 0 0 (radius / 4) (by positivity) scale hscale
      valueBound slopeBound ellipticity densityLower densityUpper matrixBound matrixLip densityLip
      prescribedLip forcingBound hvalueBound hslopeBound hellipticity hdensityLower hdensityUpper
      hmatrixBound hmatrixLip hdensityLip hprescribedLip hforcingBound
  refine ⟨matrix, density, hagreement, hdensityContinuous, hpositive,
    (fun point => hdensityLower.trans_le (hdensityBounds point).1),
    (fun row column hparity => hmatrixMixed row column hparity 0 (by simp)),
    matrixLip, hmatrixLip, hmatrixDistance, forcingBound, hforcingBound, spatialBound, hspatialBound,
    prescribedLip, hprescribedLip, exponent, hexponent, componentConstant, hcomponentConstant, ?_⟩
  intro s prescribed hprescribed hprescribedValue hprescribedGradient
  obtain ⟨prescribedExtension, hprescribedContinuous, hprescribedAgreement,
    hprescribedBound, hprescribedDistance⟩ :=
      hprescribedExtension prescribed hprescribed hprescribedValue hprescribedGradient
  have hcoefficientAgreement : ∀ point ∈ closedBall (0 : SpatialPoint) (radius / 2) ∩
      closedUpperHalfSpace (0 : SpatialIndex),
      matrix point = (chart.metricInCoordinates data point)⁻¹ ∧
      density point = chart.volumeDensity data point ∧
      prescribedExtension point = prescribed (chart.chart.symm point) := by
    intro point hp
    have hlarge := hagreement point ⟨closedBall_subset_closedBall (by linarith) hp.1, hp.2⟩
    exact ⟨hlarge.1, hlarge.2, hprescribedAgreement point hp⟩
  have hfluxSmooth : ContDiffOn ℝ 1
      (fun pair : SpatialPoint × SpatialPoint => metricViscousProfileFlux scale hscale
        (fun point => positiveMatrixFrame (matrix point)) density prescribedExtension 0 pair.1 pair.2)
      (innerRegion ×ˢ (univ : Set SpatialPoint)) :=
    (chart.profile_upper_flux_extension_C1 data (radius / 2)
      ((closedBall_subset_closedBall (by linarith)).trans htarget)
      matrix density prescribedExtension prescribed hprescribed hcoefficientAgreement scale hscale).mono (by
      intro pair hp
      exact ⟨⟨ball_subset_ball (by linarith) hp.1.1, hp.1.2⟩, hp.2⟩
    )
  refine ⟨prescribedExtension, hprescribedContinuous, hprescribedBound,
    hprescribedAgreement, hprescribedDistance, hfluxSmooth, ?_⟩
  intro function hequation hheight hgradientBoundAt
  have hinnerHeight : ∀ᵐ point ∂volume.restrict innerRegion, |innerGraph function 0 point| ≤ heightBound := by
    filter_upwards [hinnerValue function, hquasi.ae hheight, ae_restrict_mem hinnerOpen.measurableSet]
      with point hvalueAt hheightAt hp
    rw [hvalueAt]
    have hbound : |valueMap data hcompact function (inverse point)| ≤ heightBound := hheightAt
    rwa [hinverseInner hp] at hbound
  have hagree (point : SpatialPoint) (hp : point ∈ innerRegion) :
      matrix point = (chart.metricInCoordinates data point)⁻¹ ∧
      density point = chart.volumeDensity data point ∧
      prescribedExtension point = prescribed (chart.chart.symm point) :=
    ⟨(hagreement point ⟨ball_subset_closedBall (hsubset hp).1, (show 0 < point (0 : SpatialIndex) from hp.2).le⟩).1,
      (hagreement point ⟨ball_subset_closedBall (hsubset hp).1, (show 0 < point (0 : SpatialIndex) from hp.2).le⟩).2,
      hprescribedAgreement point ⟨ball_subset_closedBall (ball_subset_ball (by linarith) hp.1), (show 0 < point (0 : SpatialIndex) from hp.2).le⟩⟩
  obtain ⟨forcing, hforcingValue, hforcingBoundAt⟩ := exists_bounded_coordinate_forcing data.volume
    innerRegion hinnerOpen.measurableSet chart.chart.symm inverse hinverse hinverseInner
    measureBound hmeasureBound hmeasureInner density hdensityContinuous densityUpper hdensityUpper
    (fun point => (hdensityBounds point).2)
    (profileSourceWithin (ProfileHomotopy.dataAt data s) hcompact prescribedRegion hprescribedRegion hdomainRegion scale hscale
      prescribed hprescribed.contMDiffOn function) sourceBound
    (hsource s prescribed hprescribed.contMDiffOn hprescribedGradient function)
    (innerGraph function 0) heightBound capillarity hinnerHeight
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
    obtain ⟨hmat, hden, hpre⟩ := hagree point hp
    have hm : reflectedMatrix (0 : SpatialIndex) matrix point = matrix point := by
      ext i j
      exact signedExtension_of_nonneg 0 _ _ (le_of_lt (show (0 : ℝ) < point 0 from hp.2))
    simp only [flux, dirichletReflectedProfileFlux, metricViscousProfileFlux, hm,
      evenExtension, signedExtension_of_nonneg (0 : SpatialIndex) _ _ (le_of_lt (show (0 : ℝ) < point (0 : SpatialIndex) from hp.2)),
      hmat, hden, hpre, Function.comp_apply]
  have hdensityBound : ∀ᵐ point ∂volume.restrict innerRegion,
      ‖chart.volumeDensity data point‖ ≤ densityUpper := by
    filter_upwards [ae_restrict_mem hinnerOpen.measurableSet] with point hp
    rw [← (hagree point hp).2.1, Real.norm_eq_abs]
    exact (hdensityBounds point).2
  have hweak := profileWithin_weak_equation_on_open (ProfileHomotopy.dataAt data s) hcompact prescribedRegion hprescribedRegion
    hdomainRegion hdomainInterior chart hinterior innerRegion hinnerOpen htargetInner hinsideInner
    inverse hinverse hinverseInner measureBound hmeasureBound hmeasureInner innerGraph hinnerGraph
    hinnerValue scale hscale prescribed hprescribed.contMDiffOn hprescribed.continuous 0 capillarity
    densityUpper hdensityBound function ((memLp_congr_ae hfluxAE).mp hfluxLp) (by
      intro test
      simpa only [zero_mul, add_zero] using! hequation test)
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
        obtain ⟨hmatrix, hdensity, hprescribedAt⟩ := hagree point hp
        simp only [metricViscousProfileFlux,
          hmatrix, hdensity, hprescribedAt, hg, Function.comp_apply]
      _ = ∫ point in innerRegion, chart.volumeDensity data point *
          (profileSourceWithin (ProfileHomotopy.dataAt data s) hcompact prescribedRegion hprescribedRegion hdomainRegion
            scale hscale prescribed hprescribed.contMDiffOn function (chart.chart.symm point) -
            capillarity * innerGraph function 0 point) * test point := hweak test htest
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hforcingValue, ae_restrict_mem hinnerOpen.measurableSet] with point hf hp
        rw [hf, (hagree point hp).2.1]
  have htail := htailStructure matrix density prescribedExtension hpositive hcoercive hentries
    hmatrixDistance hmatrixMixed (fun point _ => (hdensityBounds point).1)
    (fun point _ => (hdensityBounds point).2)
    (fun first _ second _ => hdensityDistance first second)
    (fun first _ second _ => hprescribedDistance first second)
    (fun point _ => hprescribedBound point)
  have hspatialUniform (first second vector : SpatialPoint) :
      ‖dirichletReflectedProfileFlux 0 scale hscale matrix density prescribedExtension 0 first vector -
        dirichletReflectedProfileFlux 0 scale hscale matrix density prescribedExtension 0 second vector‖ ≤
          spatialBound * ‖first - second‖ * ‖vector‖ := by
    have h := htail.2.2.2.2 first second vector
    rw [metricProfileEllipticExtension_spatial_difference] at h
    exact h
  have hweightPositive (point : SpatialPoint) (_hp : point ∈ closedBall (0 : SpatialPoint) (radius / 4)) :
      0 < evenExtension (0 : SpatialIndex) density point :=
    hdensityLower.trans_le ((ViscousJangReflection.reflectedDensity_bounds 0 density
      densityLower densityUpper (fun point _ => (hdensityBounds point).1)
        (fun point _ => (hdensityBounds point).2) point).1)
  obtain ⟨weakData, hforcingEqual⟩ := exists_zero_dirichlet_profile_weak_data 0 0 (by simp)
    radius (radius / 4) (by positivity) (by linarith) scale hscale matrix density prescribedExtension
    slopeBound hslopeBound hpositive vectorLip spatialBound hvectorLip hspatialBound
    hmatrixContinuous hdensityEven hprescribedEven hweightPositive hfluxContinuous hlipschitz
    hspatialUniform (localGraph function) (hgraph function) hgradientBoundAt forcing forcingBound
    hforcingBound hforcingBoundAt htransferred
  let controlledData : ZeroDirichletProfileWeakData 0 0 radius (radius / 4)
      scale hscale matrix density prescribedExtension (localGraph function) forcingBound slopeBound :=
    { weakData with
      spatialLip := spatialBound
      spatialLip_nonneg := hspatialBound
      flux_spatial := hspatialUniform }
  obtain ⟨witness, hwitness⟩ := exists_zero_dirichlet_profile_C1_witness (by simp : (0 : SpatialPoint) 0 = 0)
    (by positivity : 0 < radius / 4) (by linarith : radius / 4 ≤ radius) hforcingBound controlledData
  have hspatialWitness : witness.spatialLip = spatialBound := by
    exact congrArg (fun value => value.spatialLip) hwitness
  have hforcingWitness : witness.upper_forcing = forcing := by
    rw [hwitness]
    exact hforcingEqual
  have hforcingOriginal : (witness.upper_forcing : SpatialPoint → ℝ) =ᵐ[volume.restrict innerRegion]
      (fun point => chart.volumeDensity data point *
        (profileSourceWithin (ProfileHomotopy.dataAt data s) hcompact prescribedRegion hprescribedRegion hdomainRegion
          scale hscale prescribed hprescribed.contMDiffOn function (chart.chart.symm point) -
            capillarity * localGraph function 0 point)) := by
    rw [hforcingWitness]
    filter_upwards [hforcingValue, localGraphRestriction_ae houterOpen.measurableSet
      hinnerOpen.measurableSet hsubset (localGraph function) 0, ae_restrict_mem hinnerOpen.measurableSet]
      with point hforceAt hvalueAt hp
    have hv : innerGraph function 0 point = localGraph function 0 point := hvalueAt
    rw [hforceAt, hv, (hagree point hp).2.1]
  have hradiusEq : radius / 4 / 8 = radius / 32 := by ring
  have hrepValue := witness.representative_upper_value
  have hrepPartial := witness.representative_upper_derivative
  rw [hradiusEq] at hrepValue hrepPartial
  refine ⟨witness, hspatialWitness.le, hforcingOriginal, hrepValue, hrepPartial, ?_⟩
  simpa only [show radius / 4 / 32 = radius / 128 by ring] using
    hholder matrix density prescribedExtension hpositive hcoercive hentries hmatrixDistance hmatrixMixed
    (fun point _ => (hdensityBounds point).1) (fun point _ => (hdensityBounds point).2)
    (fun first _ second _ => hdensityDistance first second)
    (fun first _ second _ => hprescribedDistance first second) (fun point _ => hprescribedBound point)
    radius (localGraph function) witness

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
