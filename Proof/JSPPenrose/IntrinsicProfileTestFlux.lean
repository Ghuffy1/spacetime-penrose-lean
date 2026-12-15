module

public import JSPPenrose.IntrinsicProfileFlux
public import JSPPenrose.IntrinsicLocalTestForm
public import JSPPenrose.LocalCoordinateJangFlux
public import JSPPenrose.CoordinateJangFluxL2
public import JSPPenrose.CoupledCoordinateFrame
public import JSPPenrose.MetricViscousFluxBounds

/-! The completed intrinsic profile flux has the actual metric coordinate formula. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise
open CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance profileTestMeasurableSpace : MeasurableSpace M := borel M
local instance profileTestBorelSpace : BorelSpace M := ⟨rfl⟩

def profileCoordinateFlux (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ)
    (point covector : SpatialPoint) : SpatialPoint :=
  metricProfileFlux scale hscale
    (fun coordinate => positiveMatrixFrame ((chart.metricInCoordinates data coordinate)⁻¹))
    (chart.volumeDensity data) (prescribed ∘ chart.chart.symm) point covector

theorem metricViscousProfileFlux_coordinate_split
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ) (viscosity : ℝ)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) (covector testVector : SpatialPoint) :
    inner ℝ (metricViscousProfileFlux scale hscale
      (fun coordinate => positiveMatrixFrame ((chart.metricInCoordinates data coordinate)⁻¹))
      (chart.volumeDensity data) (prescribed ∘ chart.chart.symm) viscosity point covector) testVector =
        inner ℝ (chart.profileCoordinateFlux data scale hscale prescribed point covector) testVector +
          viscosity * (chart.volumeDensity data point * inner ℝ
            (coordinatePrincipal (chart.metricInCoordinates data) point covector) testVector) := by
  have hgram := positiveMatrixFrame_gram ((chart.metricInCoordinates data point)⁻¹)
    (chart.metricInCoordinates_posDef data hpoint).inv.posSemidef
  have happ := congrArg (fun operator : SpatialPoint →L[ℝ] SpatialPoint => operator covector) hgram
  simp only [ContinuousLinearMap.comp_apply] at happ
  simpa only [profileCoordinateFlux, coordinatePrincipal, happ, inner_add_left, real_inner_smul_left] using
    congrArg (fun vector : SpatialPoint => inner ℝ vector testVector)
      (metricViscousProfileFlux_eq scale hscale
        (fun coordinate => positiveMatrixFrame ((chart.metricInCoordinates data coordinate)⁻¹))
        (chart.volumeDensity data) (prescribed ∘ chart.chart.symm) viscosity point covector)

theorem profileCoordinateFlux_pairing (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hscale : 0 < scale) (prescribed first second : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hfirst : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) first (chart.chart.symm point))
    (hsecond : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) second (chart.chart.symm point)) :
    inner ℝ (chart.profileCoordinateFlux data scale hscale prescribed point
      (gradient (first ∘ chart.chart.symm) point)) (gradient (second ∘ chart.chart.symm) point) =
        chart.volumeDensity data point * data.metric.inner (chart.chart.symm point)
          (data.profileFlux scale hscale prescribed first (chart.chart.symm point))
          (data.gradient second (chart.chart.symm point)) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let matrix := (chart.metricInCoordinates data point)⁻¹
  let covector := gradient (first ∘ chart.chart.symm) point
  have hpositive : matrix.PosDef := (chart.metricInCoordinates_posDef data hpoint).inv
  have hnorm : inner ℝ covector (Elliptic.matrixCLM matrix covector) =
      data.tangentNorm (chart.chart.symm point) (data.gradient first (chart.chart.symm point)) ^ 2 := by
    rw [real_inner_comm]
    exact (chart.gradientNorm_sq_eq_coordinate_inner_at data first hpoint hfirst).symm
  have hheight : rawCoordinateHeight scale hscale matrix (prescribed (chart.chart.symm point)) covector =
      data.profileHeight scale hscale prescribed first (chart.chart.symm point) := by
    unfold rawCoordinateHeight SmoothInitialData.profileHeight
    rw [hnorm, Real.sqrt_sq (data.tangentNorm_nonneg _ _)]
  have hweight : rawCoordinateFluxWeight scale hscale matrix
      (prescribed (chart.chart.symm point)) covector =
        data.profileWeight scale hscale prescribed first (chart.chart.symm point) := by
    unfold rawCoordinateFluxWeight
    rw [hheight, hnorm]
    rfl
  have hflux : chart.profileCoordinateFlux data scale hscale prescribed point covector =
      (chart.volumeDensity data point * rawCoordinateFluxWeight scale hscale matrix
        (prescribed (chart.chart.symm point)) covector) • Elliptic.matrixCLM matrix covector := by
    change metricProfileFlux scale hscale (fun _ : Unit => positiveMatrixFrame matrix)
      (fun _ => chart.volumeDensity data point) (fun _ => prescribed (chart.chart.symm point)) () covector = _
    exact frame_raw_flux scale hscale matrix hpositive _ _ covector
  have hpair := chart.gradient_pairing_coordinates_at data first second hpoint hfirst hsecond
  rw [hflux, real_inner_smul_left, hweight]
  change chart.volumeDensity data point * data.profileWeight scale hscale prescribed first
      (chart.chart.symm point) * inner ℝ (coordinatePrincipal (chart.metricInCoordinates data) point covector)
        (gradient (second ∘ chart.chart.symm) point) = _
  rw [← hpair]
  simp only [SmoothInitialData.profileFlux, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem generator_profileFlux_coordinateTest (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ) (hprescribed : Continuous prescribed)
    (generator : ManifoldMixedGraph.EnergyGenerator data domain hcompact)
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupport : HasCompactSupport test) (htarget : tsupport test ⊆ chart.chart.target)
    (hdomain : chart.chart.symm '' tsupport test ⊆ domain) :
    ManifoldMixedGraph.EnergyGenerator.profileFluxPairing data hcompact scale hscale prescribed generator
      (chart.coordinateTestGenerator test htest hsupport htarget hdomain) =
        ∫ point in chart.chart.target, inner ℝ
          (chart.profileCoordinateFlux data scale hscale prescribed point
            (gradient ((ManifoldMixedGraph.EnergyGenerator.toSmooth data hcompact generator : M → ℝ) ∘
              chart.chart.symm) point)) (gradient test point) := by
  let first : M → ℝ := ManifoldMixedGraph.EnergyGenerator.toSmooth data hcompact generator
  let second : M → ℝ := chart.coordinateTestLift test
  let testGenerator : ManifoldMixedGraph.EnergyGenerator data domain hcompact :=
    chart.coordinateTestGenerator test htest hsupport htarget hdomain
  let density := ManifoldMixedGraph.EnergyGenerator.profileFluxDensity
    data hcompact scale hscale prescribed generator testGenerator
  have hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first :=
    (ManifoldMixedGraph.EnergyGenerator.toSmooth data hcompact generator).property.1
  have hsecond := chart.coordinateTestLift_contMDiff test htest hsupport htarget
  have hdensity : Continuous density :=
    ManifoldMixedGraph.EnergyGenerator.profileFluxDensity_continuous
      data hcompact scale hscale prescribed hprescribed generator testGenerator
  have hzero : ∀ point, point ∉ chart.chart.source → density point = 0 := by
    intro point hpoint
    have houtside : point ∉ tsupport second := by
      intro hmember
      obtain ⟨coordinate, hcoordinate, rfl⟩ := chart.coordinateTestLift_tsupport_subset test hsupport htarget hmember
      exact hpoint (chart.chart.map_target (htarget hcoordinate))
    have hgradient : data.gradient second point = 0 := by
      letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      rw [data.gradient_eq_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp houtside)]
      unfold SmoothInitialData.gradient
      simp only [mvfderiv_zero, map_zero]
    change data.metric.inner point (data.profileFlux scale hscale prescribed first point)
      (data.gradient second point) = 0
    rw [hgradient, map_zero]
  have hmeasurable : AEStronglyMeasurable (density ∘ chart.chart.symm) (chart.coordinateVolume data) :=
    chart.aestronglyMeasurable_coordinateVolume_of_continuousOn data hinterior
      (hdensity.comp_continuousOn chart.chart.continuousOn_symm)
  change (∫ point, density point ∂data.volume) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hmap := chart.integral_volumeDensity data hinterior (density ∘ chart.chart.symm) hmeasurable
  have hleft : (∫ point in chart.chart.source, density point ∂data.volume) =
      ∫ point in chart.chart.source, (density ∘ chart.chart.symm) (chart.chart point) ∂data.volume := by
    apply setIntegral_congr_fun chart.chart.open_source.measurableSet
    intro point hpoint
    simp only [Function.comp_apply, chart.chart.left_inv hpoint]
  rw [hleft, hmap]
  apply setIntegral_congr_fun chart.chart.open_target.measurableSet
  intro point hpoint
  have hcoordinate := chart.profileCoordinateFlux_pairing data scale hscale prescribed first second hpoint
    (hfirst.mdifferentiableAt (by simp)) (hsecond.mdifferentiableAt (by simp))
  change inner ℝ (chart.profileCoordinateFlux data scale hscale prescribed point
    (gradient (first ∘ chart.chart.symm) point))
      (gradient (chart.coordinateTestLift test ∘ chart.chart.symm) point) = _ at hcoordinate
  rw [chart.coordinateTestLift_gradient_pullback test hpoint] at hcoordinate
  exact hcoordinate.symm

end

end JSPPenrose.SmoothCoordinateChart

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology ENNReal NNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicProfileTestMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicProfileTestBorelSpace : BorelSpace M := ⟨rfl⟩

theorem IntrinsicH1.profileFlux_coordinateTest_and_memLp
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (base : SpatialPoint) (radius : ℝ)
    (htarget : closedBall base radius ⊆ chart.chart.target)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (ball base radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (ball base radius)) ≤ measureBound • data.volume)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb (ball base radius))
    (hgraph : ∀ function, localGraph function ∈ W12 (ball base radius))
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] (valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ) (hprescribed : Continuous prescribed)
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupport : HasCompactSupport test) (htestBall : tsupport test ⊆ ball base radius)
    (hdomain : chart.chart.symm '' tsupport test ⊆ domain)
    (function : IntrinsicH1 data domain hcompact) :
    (profileFluxFunctional data hcompact scale hscale prescribed hprescribed function
      ((show EnergyGenerator data domain hcompact from chart.coordinateTestGenerator test htest hsupport
        (htestBall.trans (ball_subset_closedBall.trans htarget)) hdomain) : IntrinsicH1 data domain hcompact) =
        (∫ point in ball base radius, inner ℝ
          (chart.profileCoordinateFlux data scale hscale prescribed point
            (coordinateGradientMap (ball base radius) (localGraph function) point)) (gradient test point))) ∧
      MemLp (fun point => chart.profileCoordinateFlux data scale hscale prescribed point
        (coordinateGradientMap (ball base radius) (localGraph function) point)) 2
          (volume.restrict (ball base radius)) := by
  let region := ball base radius
  let compact := closedBall base radius
  let measure := volume.restrict region
  let frame := fun point => positiveMatrixFrame ((chart.metricInCoordinates data point)⁻¹)
  let density := chart.volumeDensity data
  let values := prescribed ∘ chart.chart.symm
  let flux := chart.profileCoordinateFlux data scale hscale prescribed
  let gradientMap := (coordinateGradientMap region).comp localGraph
  let testGenerator : EnergyGenerator data domain hcompact := chart.coordinateTestGenerator test htest hsupport
    (htestBall.trans (ball_subset_closedBall.trans htarget)) hdomain
  have hregion : MeasurableSet region := isOpen_ball.measurableSet
  have hclosed : IsCompact compact := isCompact_closedBall base radius
  have hinverseContinuous : ContinuousOn (fun point => (chart.metricInCoordinates data point)⁻¹) compact :=
    fun point hpoint => (contDiffAt_tensor_inverse (chart.metricInCoordinates_contDiffAt data (htarget hpoint))
      (chart.metricInCoordinates_posDef data (htarget hpoint)).det_pos.ne').continuousAt.continuousWithinAt
  have hframeContinuous : ContinuousOn frame compact := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact positiveMatrixFrame_continuous _ hinverseContinuous.domRestrict
      (fun point => (chart.metricInCoordinates_posDef data (htarget point.property)).inv.posSemidef)
  have hdensityContinuous : ContinuousOn density compact := (chart.volumeDensity_continuousOn data).mono htarget
  have hvaluesContinuous : ContinuousOn values compact :=
    (hprescribed.comp_continuousOn chart.chart.continuousOn_symm).mono htarget
  obtain ⟨rawFrameBound, hframeBound⟩ := hclosed.exists_bound_of_continuousOn hframeContinuous
  obtain ⟨rawDensityBound, hdensityBound⟩ := hclosed.exists_bound_of_continuousOn hdensityContinuous
  let frameBound := max rawFrameBound 0
  let densityBound := max rawDensityBound 0
  let constant := densityBound * Real.exp 1 * frameBound ^ 2
  have hconstant : 0 ≤ constant := by dsimp only [constant, frameBound, densityBound]; positivity
  have hframeAE : AEStronglyMeasurable frame measure :=
    (hframeContinuous.mono ball_subset_closedBall).aestronglyMeasurable hregion
  have hdensityAE : AEStronglyMeasurable density measure :=
    (hdensityContinuous.mono ball_subset_closedBall).aestronglyMeasurable hregion
  have hvaluesAE : AEStronglyMeasurable values measure :=
    (hvaluesContinuous.mono ball_subset_closedBall).aestronglyMeasurable hregion
  have hbound : ∀ᵐ point ∂measure, ∀ first second : SpatialPoint,
      ‖flux point first - flux point second‖ ≤ constant * ‖first - second‖ := by
    filter_upwards [ae_restrict_mem hregion] with point hpoint first second
    have hdensityAt : |density point| ≤ densityBound := by
      simpa only [Real.norm_eq_abs] using
        (hdensityBound point (ball_subset_closedBall hpoint)).trans (le_max_left _ _)
    have h := metricViscousProfileFlux_lipschitz_bound scale hscale frame density values 0
      frameBound densityBound (le_max_right _ _) (le_max_right _ _) point
      ((hframeBound point (ball_subset_closedBall hpoint)).trans (le_max_left _ _))
      hdensityAt first second
    simpa only [flux, SmoothCoordinateChart.profileCoordinateFlux, frame, density, values, constant,
      metricViscousProfileFlux_eq, zero_smul, add_zero, abs_zero] using h
  have hfluxMem (field : Lp SpatialPoint 2 measure) :
      MemLp (fun point => flux point (field point)) 2 measure := by
    have htransformed := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hframeAE.prodMk (Lp.memLp field).aestronglyMeasurable)
    have hprofile := (profileSpatialFlux_continuous scale hscale (id : ℝ → ℝ) continuous_id)
      |>.comp_aestronglyMeasurable (hvaluesAE.prodMk htransformed)
    have hadjoint := ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hframeAE
    have hmeasurable : AEStronglyMeasurable (fun point => flux point (field point)) measure :=
      hdensityAE.smul ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hadjoint.prodMk hprofile))
    apply (Lp.memLp field).of_le_mul (c := constant) hmeasurable
    filter_upwards [hbound] with point hpoint
    simpa only [flux, SmoothCoordinateChart.profileCoordinateFlux, metricProfileFlux_zero, sub_zero]
      using hpoint (field point) 0
  let localFlux := fun field : Lp SpatialPoint 2 measure =>
    (hfluxMem field).toLp (fun point => flux point (field point))
  have hfluxAE (field : Lp SpatialPoint 2 measure) :
      (localFlux field : SpatialPoint → SpatialPoint) =ᵐ[measure] fun point => flux point (field point) :=
    (hfluxMem field).coeFn_toLp
  have hfluxContinuous : Continuous localFlux := by
    apply (show LipschitzWith ⟨constant, hconstant⟩ localFlux from ?_).continuous
    apply LipschitzWith.of_dist_le_mul
    intro first second
    rw [dist_eq_norm, dist_eq_norm]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hfluxAE first, hfluxAE second, Lp.coeFn_sub (localFlux first) (localFlux second),
      Lp.coeFn_sub first second, hbound] with point hfirst hsecond hflux hfield hpoint
    simp only [hflux, hfield, Pi.sub_apply, hfirst, hsecond]
    exact hpoint (first point) (second point)
  have htestContinuous : Continuous (gradient test) := by
    change Continuous (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ test point))
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp (htest.continuous_fderiv (by simp))
  have htestLp : MemLp (gradient test) 2 measure :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hregion hclosed ball_subset_closedBall
      htestContinuous.continuousOn 2
  let testClass := htestLp.toLp (gradient test)
  let coordinateForm := fun value : IntrinsicH1 data domain hcompact => inner ℝ (localFlux (gradientMap value)) testClass
  have hcoordinateContinuous : Continuous coordinateForm :=
    (hfluxContinuous.comp gradientMap.continuous).inner continuous_const
  have hformula (value : IntrinsicH1 data domain hcompact) : coordinateForm value =
      ∫ point in region, inner ℝ (flux point (gradientMap value point)) (gradient test point) := by
    change inner ℝ (localFlux (gradientMap value)) testClass = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hfluxAE (gradientMap value), htestLp.coeFn_toLp] with point hflux htest
    rw [hflux, htest]
  have hequal (value : IntrinsicH1 data domain hcompact) :
      profileFluxFunctional data hcompact scale hscale prescribed hprescribed value testGenerator = coordinateForm value := by
    have hleft := (profileFluxFunctional_lipschitz data hcompact scale hscale prescribed
      hprescribed).continuous
    refine UniformSpace.Completion.induction_on value
      (isClosed_eq (hleft.clm_apply continuous_const) hcoordinateContinuous) ?_
    intro generator
    let scalar : M → ℝ := EnergyGenerator.toSmooth data hcompact generator
    have hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar :=
      (EnergyGenerator.toSmooth data hcompact generator).property.1
    have hquasi : QuasiMeasurePreserving inverse measure data.volume :=
      ⟨hinverse.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdomination⟩
    have hpullvalue := hquasi.ae_eq_comp (EnergyGenerator.valueLp_ae data hcompact generator)
    have hlocalvalue := hvalue (generator : IntrinsicH1 data domain hcompact)
    rw [valueMap_coe] at hlocalvalue
    have hscalarValue : (localGraph (generator : IntrinsicH1 data domain hcompact) 0 : SpatialPoint → ℝ)
        =ᵐ[measure] scalar ∘ chart.chart.symm := by
      filter_upwards [hlocalvalue, hpullvalue, ae_restrict_mem hregion] with point hlocal hglobal hpoint
      rw [hlocal]
      change EnergyGenerator.valueLp data hcompact generator (chart.chart.symm point) = _
      have hglobal' : EnergyGenerator.valueLp data hcompact generator (inverse point) = scalar (inverse point) := hglobal
      rwa [hinverseEq hpoint] at hglobal'
    have hcoordinate : ContDiffOn ℝ 1 (scalar ∘ chart.chart.symm) region := by
      intro point hpoint
      exact ((chart.scalar_contDiffAt scalar hscalar (htarget (ball_subset_closedBall hpoint))).of_le
        (by norm_num : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))).contDiffWithinAt
    have hpartials := coordinate_partials_eq_of_mem_W12 isOpen_ball
      (localGraph (generator : IntrinsicH1 data domain hcompact)) (hgraph _) _ hcoordinate hscalarValue
    have hgradient : (gradientMap (generator : IntrinsicH1 data domain hcompact) : SpatialPoint → SpatialPoint)
        =ᵐ[measure] gradient (scalar ∘ chart.chart.symm) := by
      filter_upwards [coordinateGradientMap_ae region (localGraph (generator : IntrinsicH1 data domain hcompact)),
        ae_all_iff.mpr hpartials] with point hvector hpartial
      change (coordinateGradientMap region (localGraph (generator : IntrinsicH1 data domain hcompact)) :
        SpatialPoint → SpatialPoint) point = _
      rw [hvector]
      ext direction
      exact (hpartial direction).trans (gradient_coordinate_apply _ _ direction).symm
    rw [profileFluxFunctional_coe, EnergyGenerator.profileFluxExtendedFunctional_coe,
      chart.generator_profileFlux_coordinateTest data hcompact hinterior scale hscale prescribed hprescribed generator
        test htest hsupport (htestBall.trans (ball_subset_closedBall.trans htarget)) hdomain, hformula]
    calc
      (∫ point in chart.chart.target, inner ℝ (flux point (gradient (scalar ∘ chart.chart.symm) point))
          (gradient test point)) = ∫ point in region, inner ℝ
            (flux point (gradient (scalar ∘ chart.chart.symm) point)) (gradient test point) := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero chart.chart.open_target.measurableSet
          (ball_subset_closedBall.trans htarget)
        intro point hpoint
        have hzero : gradient test point = 0 := by
          unfold gradient
          rw [fderiv_of_notMem_tsupport ℝ (fun h => hpoint.2 (htestBall h)), map_zero]
        rw [hzero, inner_zero_right]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hgradient] with point hpoint
        rw [hpoint]
  exact ⟨(hequal function).trans (hformula function), hfluxMem (gradientMap function)⟩


theorem IntrinsicH1.profileFlux_coordinateTest
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (base : SpatialPoint) (radius : ℝ)
    (htarget : closedBall base radius ⊆ chart.chart.target)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (ball base radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (ball base radius)) ≤ measureBound • data.volume)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb (ball base radius))
    (hgraph : ∀ function, localGraph function ∈ W12 (ball base radius))
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] (valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ) (hprescribed : Continuous prescribed)
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupport : HasCompactSupport test) (htestBall : tsupport test ⊆ ball base radius)
    (hdomain : chart.chart.symm '' tsupport test ⊆ domain)
    (function : IntrinsicH1 data domain hcompact) :
    profileFluxFunctional data hcompact scale hscale prescribed hprescribed function
      ((show EnergyGenerator data domain hcompact from chart.coordinateTestGenerator test htest hsupport
        (htestBall.trans (ball_subset_closedBall.trans htarget)) hdomain) : IntrinsicH1 data domain hcompact) =
        ∫ point in ball base radius, inner ℝ
          (chart.profileCoordinateFlux data scale hscale prescribed point
            (coordinateGradientMap (ball base radius) (localGraph function) point)) (gradient test point) := by
  exact (profileFlux_coordinateTest_and_memLp data hcompact chart hinterior base radius htarget
    inverse hinverse hinverseEq measureBound hmeasureBound hdomination localGraph hgraph hvalue
    scale hscale prescribed hprescribed test htest hsupport htestBall hdomain function).1


theorem IntrinsicH1.viscousProfileFlux_coordinateTest
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (base : SpatialPoint) (radius : ℝ)
    (htarget : closedBall base radius ⊆ chart.chart.target)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (ball base radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (ball base radius)) ≤ measureBound • data.volume)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb (ball base radius))
    (hgraph : ∀ function, localGraph function ∈ W12 (ball base radius))
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] (valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ) (hprescribed : Continuous prescribed)
    (viscosity : ℝ) (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupport : HasCompactSupport test) (htestBall : tsupport test ⊆ ball base radius)
    (hdomain : chart.chart.symm '' tsupport test ⊆ domain)
    (function : IntrinsicH1 data domain hcompact) :
    profileFluxFunctional data hcompact scale hscale prescribed hprescribed function
      ((show EnergyGenerator data domain hcompact from chart.coordinateTestGenerator test htest hsupport
        (htestBall.trans (ball_subset_closedBall.trans htarget)) hdomain) : IntrinsicH1 data domain hcompact) +
      viscosity * dirichletForm data hcompact function
        ((show EnergyGenerator data domain hcompact from chart.coordinateTestGenerator test htest hsupport
          (htestBall.trans (ball_subset_closedBall.trans htarget)) hdomain) : IntrinsicH1 data domain hcompact) =
        ∫ point in ball base radius, inner ℝ (metricViscousProfileFlux scale hscale
          (fun coordinate => positiveMatrixFrame ((chart.metricInCoordinates data coordinate)⁻¹))
          (chart.volumeDensity data) (prescribed ∘ chart.chart.symm) viscosity point
            (coordinateGradientMap (ball base radius) (localGraph function) point)) (gradient test point) := by
  let region := ball base radius
  let compact := closedBall base radius
  let measure := volume.restrict region
  let gradientField := coordinateGradientMap region (localGraph function)
  let coefficient := coordinatePrincipal (chart.metricInCoordinates data)
  let density := chart.volumeDensity data
  let testVector := fun point => density point • coefficient point (gradient test point)
  obtain ⟨hprofile, hprofileLp⟩ := profileFlux_coordinateTest_and_memLp
    data hcompact chart hinterior base radius htarget inverse hinverse hinverseEq measureBound
    hmeasureBound hdomination localGraph hgraph hvalue scale hscale prescribed hprescribed
    test htest hsupport htestBall hdomain function
  have hlinear := dirichletForm_coordinateTest data hcompact chart hinterior base radius htarget
    inverse hinverse hinverseEq measureBound hmeasureBound hdomination localGraph hgraph hvalue
    test htest hsupport htestBall hdomain function
  have hregion : MeasurableSet region := isOpen_ball.measurableSet
  have hclosed : IsCompact compact := isCompact_closedBall base radius
  have htestContinuous : Continuous (gradient test) := by
    change Continuous (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ test point))
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp (htest.continuous_fderiv (by simp))
  have htestLp : MemLp (gradient test) 2 measure :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hregion hclosed ball_subset_closedBall
      htestContinuous.continuousOn 2
  have hcoefficientContinuous : ContinuousOn coefficient compact :=
    fun point hpoint => (chart.inverseMetric_contDiffAt data (htarget hpoint)).continuousAt.continuousWithinAt
  have htestVectorContinuous : ContinuousOn testVector compact :=
    ((chart.volumeDensity_continuousOn data).mono htarget).smul
      (hcoefficientContinuous.clm_apply htestContinuous.continuousOn)
  have htestVectorLp : MemLp testVector 2 measure :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hregion hclosed ball_subset_closedBall
      htestVectorContinuous 2
  have hprofileIntegral : Integrable (fun point => inner ℝ
      (chart.profileCoordinateFlux data scale hscale prescribed point (gradientField point))
      (gradient test point)) measure := by
    apply (L2.integrable_inner (𝕜 := ℝ)
      (hprofileLp.toLp _) (htestLp.toLp _)).congr
    filter_upwards [hprofileLp.coeFn_toLp, htestLp.coeFn_toLp] with point hflux htestPoint
    rw [hflux, htestPoint]
  have hlinearIntegral : Integrable (fun point => density point *
      inner ℝ (coefficient point (gradientField point)) (gradient test point)) measure := by
    apply (L2.integrable_inner (𝕜 := ℝ) (htestVectorLp.toLp _) gradientField).congr
    filter_upwards [htestVectorLp.coeFn_toLp, ae_restrict_mem hregion] with point htestPoint hpoint
    rw [htestPoint]
    change inner ℝ (density point • coefficient point (gradient test point)) (gradientField point) = _
    rw [real_inner_smul_left]
    have hsymm := coordinatePrincipal_symmetric
      (chart.metricInCoordinates_posDef data (htarget (ball_subset_closedBall hpoint)))
    have hpair : inner ℝ (coefficient point (gradient test point)) (gradientField point) =
        inner ℝ (gradient test point) (coefficient point (gradientField point)) :=
      hsymm (gradient test point) (gradientField point)
    exact congrArg (fun value : ℝ => density point * value)
      (hpair.trans (real_inner_comm _ _))
  rw [hprofile, hlinear, ← integral_const_mul,
    ← integral_add hprofileIntegral (hlinearIntegral.const_mul viscosity)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hregion] with point hpoint
  exact (chart.metricViscousProfileFlux_coordinate_split data scale hscale prescribed viscosity
    (htarget (ball_subset_closedBall hpoint)) (gradientField point) (gradient test point)).symm

end

end JSPPenrose.ManifoldMixedGraph
