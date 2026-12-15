import JSPPenrose.UniformInteriorChartCoefficients
import JSPPenrose.UniformInteriorProfileHolder
import JSPPenrose.ScalarPathSource
import JSPPenrose.BoundedCoordinateForcing
import JSPPenrose.IntrinsicProfileWithinOpenEquation
import JSPPenrose.IntrinsicProfileZeroC1

/-! The original intrinsic first equation has a common derivative modulus in each fixed interior chart. -/



set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section
set_option maxHeartbeats 1400000

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold Topology ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding CoupledWarp NonlinearEvans

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance uniformIntrinsicInteriorMeasurableSpace : MeasurableSpace M := borel M
local instance uniformIntrinsicInteriorBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_homotopy_interior_holder
    (data : SmoothInitialData M) {domain : Set M} (hopen : IsOpen domain)
    (hcompact : IsCompact (closure domain))
    (prescribedRegion : Set M) (hprescribedRegion : UniqueMDiffOn (𝓡∂ 3) prescribedRegion)
    (hdomainRegion : closure domain ⊆ prescribedRegion)
    (hdomainInterior : domain ⊆ interior prescribedRegion)
    (chart : SmoothCoordinateChart M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall center radius ⊆ chart.chart.target)
    (hinside : chart.chart.symm '' closedBall center radius ⊆ domain)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (ball center radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (ball center radius)) ≤ measureBound • data.volume)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb (ball center radius))
    (hgraph : ∀ function, localGraph function ∈ W12 (ball center radius))
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball center radius)] (valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm)
    (scale : ℝ) (hscale : 0 < scale) (capillarity : ℝ)
    (valueBound gradientBound heightBound slopeBound : ℝ)
    (hvalueBound : 0 ≤ valueBound) (hgradientBound : 0 ≤ gradientBound)
    (hheightBound : 0 ≤ heightBound) (hslopeBound : 0 ≤ slopeBound) :
    ∃ exponent > (0 : ℝ), exponent ≤ 1 ∧ ∃ constant ≥ (0 : ℝ),
      ∀ (s : ℝ) (prescribed : M → ℝ) (hprescribed : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed),
      (∀ point ∈ prescribedRegion, |prescribed point| ≤ valueBound) →
      (∀ point ∈ prescribedRegion,
        data.tangentNorm point (data.gradientWithin prescribedRegion prescribed point) ≤ gradientBound) →
      ∀ function : IntrinsicH1 data domain hcompact,
      (∀ test : IntrinsicH1 data domain hcompact,
        profileFluxFunctional data hcompact scale hscale prescribed hprescribed.continuous function test +
          capillarity * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
          inner ℝ (profileSourceWithin (ProfileHomotopy.dataAt data s) hcompact prescribedRegion hprescribedRegion hdomainRegion
            scale hscale prescribed hprescribed.contMDiffOn function) (valueMap data hcompact test)) →
      (∀ᵐ point ∂data.volume, |valueMap data hcompact function point| ≤ heightBound) →
      (∀ᵐ point ∂data.volume, gradientMagnitude data hcompact function point ≤ slopeBound) →
      ∀ representative : M → ℝ, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 representative domain →
      (representative =ᵐ[data.volume.restrict domain] valueMap data hcompact function) →
      (∀ direction, ∀ first ∈ ball center (radius / 4), ∀ second ∈ ball center (radius / 4),
        |partialD direction (representative ∘ chart.chart.symm) second -
          partialD direction (representative ∘ chart.chart.symm) first| ≤
          constant * dist second first ^ exponent) ∧
      ∀ first ∈ ball center (radius / 4), ∀ second ∈ ball center (radius / 4),
        ‖fderiv ℝ (representative ∘ chart.chart.symm) second -
          fderiv ℝ (representative ∘ chart.chart.symm) first‖ ≤
          (3 * constant) * dist second first ^ exponent := by
  let region := ball center radius
  have hballInside : chart.chart.symm '' region ⊆ domain :=
    (image_mono ball_subset_closedBall).trans hinside
  have hballTarget : region ⊆ chart.chart.target := ball_subset_closedBall.trans htarget
  have hclosedRegion : chart.chart.symm '' closedBall center radius ⊆ interior prescribedRegion :=
    hinside.trans hdomainInterior
  obtain ⟨matrix, density, hmatrix, hpositive, hdensity, hagree,
    matrixLower, hmatrixLower, matrixBound, hmatrixBound, densityLower, hdensityLower,
    densityBound, hdensityBound, matrixLip, hmatrixLip, densityLip, hdensityLip,
    prescribedLip, hprescribedLip, hmatrixNorm, hcoercive, hdensityMin, hdensityMax,
    hmatrixDistance, hdensityDistance, hextend⟩ :=
    chart.exists_uniform_interior_profile_coefficients data prescribedRegion center radius hradius
      htarget hclosedRegion valueBound gradientBound hgradientBound
  obtain ⟨sourceBound, hsourceBound, hsource⟩ := uniform_homotopy_source_ae_bound
    data hcompact prescribedRegion hprescribedRegion hdomainRegion scale hscale gradientBound hgradientBound
  let coordinateSlope := slopeBound / Real.sqrt matrixLower
  have hcoordinateSlope : 0 ≤ coordinateSlope := div_nonneg hslopeBound (Real.sqrt_nonneg _)
  let forcingBound := densityBound * (sourceBound + |capillarity| * heightBound)
  have hforcingBound : 0 ≤ forcingBound := by dsimp only [forcingBound]; positivity
  obtain ⟨exponent, hexponent, hexponentOne, constant, hconstant, huniform⟩ :=
    exists_uniform_interior_profile_holder center radius scale hradius hscale
      valueBound coordinateSlope matrixLower matrixBound densityLower densityBound
      matrixLip densityLip prescribedLip forcingBound hvalueBound hcoordinateSlope
      hmatrixLower hmatrixBound hdensityLower hdensityBound hmatrixLip hdensityLip
      hprescribedLip hforcingBound
  let frame := fun point => positiveMatrixFrame (matrix point)
  have hframe : Continuous frame :=
    positiveMatrixFrame_continuous matrix hmatrix (fun point => (hpositive point).posSemidef)
  obtain ⟨rawFrameBound, hrawFrameBound⟩ :=
    (isCompact_closedBall center radius).exists_bound_of_continuousOn hframe.continuousOn
  let frameBound := max rawFrameBound 0
  have hframeBound : 0 ≤ frameBound := le_max_right _ _
  have hframeAt (point : SpatialPoint) (hp : point ∈ region) : ‖frame point‖ ≤ frameBound :=
    (hrawFrameBound point (ball_subset_closedBall hp)).trans (le_max_left _ _)
  have hquasi : QuasiMeasurePreserving inverse (volume.restrict region) data.volume :=
    ⟨hinverse.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdomination⟩
  refine ⟨exponent, hexponent, hexponentOne, constant, hconstant, ?_⟩
  intro s prescribed hprescribed hprescribedValue hprescribedGradient function hequation
    hheight hslope representative hrepresentative hrepresentativeValue
  obtain ⟨extension, hextension, hextensionEq, hextensionBound, hextensionLip⟩ :=
    hextend prescribed hprescribed hprescribedValue hprescribedGradient
  have hcoordinateCoercive (point : SpatialPoint) (hp : point ∈ region) (vector : SpatialPoint) :
      matrixLower * ‖vector‖ ^ 2 ≤
        inner ℝ (coordinatePrincipal (chart.metricInCoordinates data) point vector) vector := by
    have h := hcoercive point (ball_subset_closedBall hp) vector
    rw [(hagree point (ball_subset_closedBall hp)).1] at h
    simpa only [coordinatePrincipal, real_inner_comm] using h
  have hgradientBound := coordinate_gradient_bound_of_intrinsic_magnitude data hcompact chart
    center radius hradius htarget inverse hinverse hinverseEq measureBound hmeasureBound hdomination
    localGraph hgraph hvalue matrixLower hmatrixLower hcoordinateCoercive function slopeBound hslopeBound hslope
  have hlocalHeight : ∀ᵐ point ∂volume.restrict region, |localGraph function 0 point| ≤ heightBound := by
    filter_upwards [hvalue function, hquasi.ae hheight, ae_restrict_mem isOpen_ball.measurableSet]
      with point hv hh hp
    rw [hv]
    have h := hh
    change |valueMap data hcompact function (inverse point)| ≤ heightBound at h
    simpa only [hinverseEq hp, Function.comp_apply] using h
  obtain ⟨forcing, hforcing, hforcingAt⟩ := exists_bounded_coordinate_forcing data.volume
    region isOpen_ball.measurableSet chart.chart.symm inverse hinverse hinverseEq measureBound
    hmeasureBound hdomination density hdensity densityBound hdensityBound hdensityMax
    (profileSourceWithin (ProfileHomotopy.dataAt data s) hcompact prescribedRegion hprescribedRegion hdomainRegion scale hscale
      prescribed hprescribed.contMDiffOn function) sourceBound
    (hsource s prescribed hprescribed.contMDiffOn hprescribedGradient function)
    (localGraph function 0) heightBound capillarity hlocalHeight
  let vector := coordinateGradientMap region (localGraph function)
  let flux := metricViscousProfileFlux scale hscale frame density extension 0
  have hfluxContinuous : Continuous (Function.uncurry flux) :=
    metricViscousProfileFlux_continuous scale hscale frame hframe density extension hdensity hextension 0
  have hfluxMem : MemLp (fun point => flux point (vector point)) 2 (volume.restrict region) := by
    have hmeasurable : AEStronglyMeasurable (fun point => flux point (vector point)) (volume.restrict region) := (hfluxContinuous.measurable.comp
      (measurable_id.prodMk (Lp.stronglyMeasurable vector).measurable)).aestronglyMeasurable
    apply (Lp.memLp vector).of_le_mul
      (c := densityBound * (Real.exp 1 + |(0 : ℝ)|) * frameBound ^ 2) hmeasurable
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hp
    simpa only [flux, metricViscousProfileFlux_zero, sub_zero] using
      metricViscousProfileFlux_lipschitz_bound scale hscale frame density extension 0
        frameBound densityBound hframeBound hdensityBound point (hframeAt point hp)
        (hdensityMax point) (vector point) 0
  have hfluxEq : (fun point => flux point (vector point)) =ᵐ[volume.restrict region]
      fun point => metricViscousProfileFlux scale hscale
        (fun other => positiveMatrixFrame ((chart.metricInCoordinates data other)⁻¹))
        (chart.volumeDensity data) (prescribed ∘ chart.chart.symm) 0 point (vector point) := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hp
    obtain ⟨hm, hd⟩ := hagree point (ball_subset_closedBall hp)
    simp only [flux, frame, metricViscousProfileFlux, hm, hd,
      hextensionEq (ball_subset_closedBall hp), Function.comp_apply]
  have hdensityAt : ∀ᵐ point ∂volume.restrict region, ‖chart.volumeDensity data point‖ ≤ densityBound := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hp
    rw [← (hagree point (ball_subset_closedBall hp)).2, Real.norm_eq_abs]
    exact hdensityMax point
  have hweak := profileWithin_weak_equation_on_open (ProfileHomotopy.dataAt data s) hcompact prescribedRegion hprescribedRegion
    hdomainRegion hdomainInterior chart hinterior region isOpen_ball hballTarget hballInside inverse
    hinverse hinverseEq measureBound hmeasureBound hdomination localGraph hgraph hvalue scale hscale
    prescribed hprescribed.contMDiffOn hprescribed.continuous 0 capillarity densityBound hdensityAt
    function ((memLp_congr_ae hfluxEq).mp hfluxMem) (by
      intro test
      simpa only [zero_mul, add_zero] using! hequation test)
  have hvector : vector =ᵐ[volume.restrict region]
      vectorOfClasses (fun row => localGraph function row.succ) :=
    (coordinateGradientMap_ae _ _).trans (vectorOfClasses_ae _).symm
  have htransferred (test : SpatialPoint → ℝ) (htest : IsTestFn region test) :
      (∫ point in region, inner ℝ
        (flux point (vectorOfClasses (fun row => localGraph function row.succ) point)) (gradient test point)) =
      ∫ point in region, forcing point * test point := by
    calc
      _ = ∫ point in region, inner ℝ
          (metricViscousProfileFlux scale hscale
            (fun other => positiveMatrixFrame ((chart.metricInCoordinates data other)⁻¹))
            (chart.volumeDensity data) (prescribed ∘ chart.chart.symm) 0 point (vector point))
          (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [hfluxEq, hvector] with point hf hv
        rw [← hv, hf]
      _ = ∫ point in region, chart.volumeDensity data point *
          (profileSourceWithin (ProfileHomotopy.dataAt data s) hcompact prescribedRegion hprescribedRegion hdomainRegion
            scale hscale prescribed hprescribed.contMDiffOn function (chart.chart.symm point) -
            capillarity * localGraph function 0 point) * test point := hweak test htest
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hforcing, ae_restrict_mem isOpen_ball.measurableSet] with point hf hp
        rw [hf, (hagree point (ball_subset_closedBall hp)).2]
  have hscalar : ContDiffOn ℝ 1 (representative ∘ chart.chart.symm) region := by
    intro point hp
    exact (chart.scalar_contDiffAt_of_contMDiffAt_one representative (hballTarget hp)
      ((hrepresentative _ (hballInside (mem_image_of_mem _ hp))).contMDiffAt
        (hopen.mem_nhds (hballInside (mem_image_of_mem _ hp))))).contDiffWithinAt
  have hrepresentativeGlobal : ∀ᵐ point ∂data.volume, point ∈ domain →
      representative point = valueMap data hcompact function point :=
    (ae_restrict_iff' hopen.measurableSet).mp hrepresentativeValue
  have hscalarValue : (representative ∘ chart.chart.symm) =ᵐ[volume.restrict region] localGraph function 0 := by
    filter_upwards [hquasi.ae hrepresentativeGlobal, hvalue function, ae_restrict_mem isOpen_ball.measurableSet]
      with point hr hv hp
    have hm : inverse point ∈ domain := by rw [hinverseEq hp]; exact hballInside (mem_image_of_mem _ hp)
    have hequal := hr hm
    rw [hinverseEq hp] at hequal
    simpa only [Function.comp_apply] using hequal.trans hv.symm
  exact huniform matrix density extension hmatrix (fun point => (hpositive point).posSemidef)
    hdensity hextension (fun point _ => hpositive point) hmatrixNorm hcoercive hdensityMin
    (fun point _ => hdensityMax point) hmatrixDistance hdensityDistance hextensionLip hextensionBound
    (localGraph function) (hgraph function) hgradientBound forcing hforcingAt htransferred
    (representative ∘ chart.chart.symm) hscalar hscalarValue

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
