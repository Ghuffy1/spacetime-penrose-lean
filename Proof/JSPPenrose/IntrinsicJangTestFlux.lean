module

public import JSPPenrose.IntrinsicNonlinearFlux
public import JSPPenrose.LocalCoordinateJangFlux
public import JSPPenrose.CoordinateJangFluxL2
public import JSPPenrose.IntrinsicLocalTestForm

/-!
The completed nonlinear Jang flux agrees with the actual coordinate
flux against a smooth compactly supported coordinate test. The local
H1 map supplies the gradient, and its L2 flux is continuous in the same
completed intrinsic function.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace ENNReal

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance generatorJangTestMeasurableSpace : MeasurableSpace M := borel M
local instance generatorJangTestBorelSpace : BorelSpace M := ⟨rfl⟩

theorem generator_viscousFlux_coordinateTest (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (generator : ManifoldMixedGraph.EnergyGenerator data domain hcompact)
    (viscosity : ℝ) (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupport : HasCompactSupport test) (htarget : tsupport test ⊆ chart.chart.target)
    (hdomain : chart.chart.symm '' tsupport test ⊆ domain) :
    ManifoldMixedGraph.EnergyGenerator.jangFluxPairing data hcompact generator
        (chart.coordinateTestGenerator test htest hsupport htarget hdomain) +
      viscosity * ManifoldMixedGraph.IntrinsicH1.dirichletForm data hcompact
        (generator : ManifoldMixedGraph.IntrinsicH1 data domain hcompact)
        ((show ManifoldMixedGraph.EnergyGenerator data domain hcompact from
          chart.coordinateTestGenerator test htest hsupport htarget hdomain) :
            ManifoldMixedGraph.IntrinsicH1 data domain hcompact) =
      ∫ point in chart.chart.target,
        inner ℝ (chart.jangCoordinateFlux data viscosity point
          (gradient ((ManifoldMixedGraph.EnergyGenerator.toSmooth data hcompact generator : M → ℝ) ∘
            chart.chart.symm) point)) (gradient test point) := by
  let first : M → ℝ := ManifoldMixedGraph.EnergyGenerator.toSmooth data hcompact generator
  let second : M → ℝ := chart.coordinateTestLift test
  let testGenerator : ManifoldMixedGraph.EnergyGenerator data domain hcompact :=
    chart.coordinateTestGenerator test htest hsupport htarget hdomain
  let density : M → ℝ := fun point =>
    ManifoldMixedGraph.EnergyGenerator.jangFluxDensity data hcompact generator testGenerator point +
      viscosity * ManifoldMixedGraph.scalarGradientPairingDensity data first second point
  have hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first :=
    (ManifoldMixedGraph.EnergyGenerator.toSmooth data hcompact generator).property.1
  have hsecond := chart.coordinateTestLift_contMDiff test htest hsupport htarget
  have hpair := ManifoldMixedGraph.scalarGradientPairingDensity_integrable data first second
    hfirst hsecond (ManifoldMixedGraph.generator_compact_support hcompact
      (ManifoldMixedGraph.EnergyGenerator.toSmooth data hcompact generator))
  have hflux := ManifoldMixedGraph.EnergyGenerator.jangFluxDensity_integrable
    data hcompact generator testGenerator
  have hdensity : Continuous density :=
    (ManifoldMixedGraph.EnergyGenerator.jangFluxDensity_continuous data hcompact generator testGenerator).add
      ((ManifoldMixedGraph.scalarGradientPairingDensity_continuous data first second hfirst hsecond).const_mul viscosity)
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
    change data.metric.inner point (data.jangFlux first point) (data.gradient second point) +
      viscosity * data.metric.inner point (data.gradient first point) (data.gradient second point) = 0
    rw [hgradient, map_zero, map_zero, mul_zero, add_zero]
  have hmeasurable : AEStronglyMeasurable (density ∘ chart.chart.symm) (chart.coordinateVolume data) :=
    chart.aestronglyMeasurable_coordinateVolume_of_continuousOn data hinterior
      (hdensity.comp_continuousOn chart.chart.continuousOn_symm)
  erw [ManifoldMixedGraph.IntrinsicH1.dirichletForm_coe,
    ManifoldMixedGraph.EnergyGenerator.jangFluxPairing, ← integral_const_mul, ← integral_add hflux (hpair.const_mul viscosity)]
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
  have hcoordinate := chart.jangCoordinateFlux_pairing data first second viscosity hpoint
    (hfirst.mdifferentiableAt (by simp)) (hsecond.mdifferentiableAt (by simp))
  change inner ℝ (chart.jangCoordinateFlux data viscosity point
      (gradient (first ∘ chart.chart.symm) point))
      (gradient (chart.coordinateTestLift test ∘ chart.chart.symm) point) = _ at hcoordinate
  rw [chart.coordinateTestLift_gradient_pullback test hpoint] at hcoordinate
  exact hcoordinate.symm

end

end JSPPenrose.SmoothCoordinateChart

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace ENNReal
open EllipticPdes.Sobolev

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicJangTestMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicJangTestBorelSpace : BorelSpace M := ⟨rfl⟩

theorem IntrinsicH1.viscousFlux_coordinateTest
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (base : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall base radius ⊆ chart.chart.target)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (ball base radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (ball base radius)) ≤ measureBound • data.volume)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb (ball base radius))
    (hgraph : ∀ function, localGraph function ∈ W12 (ball base radius))
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)]
        (valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm)
    (viscosity : ℝ) (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupport : HasCompactSupport test) (htestBall : tsupport test ⊆ ball base radius)
    (hdomain : chart.chart.symm '' tsupport test ⊆ domain)
    (function : IntrinsicH1 data domain hcompact) :
    jangFluxFunctional data hcompact function
        ((show EnergyGenerator data domain hcompact from
          chart.coordinateTestGenerator test htest hsupport
            (htestBall.trans (ball_subset_closedBall.trans htarget)) hdomain) :
              IntrinsicH1 data domain hcompact) +
      viscosity * dirichletForm data hcompact function
        ((show EnergyGenerator data domain hcompact from
          chart.coordinateTestGenerator test htest hsupport
            (htestBall.trans (ball_subset_closedBall.trans htarget)) hdomain) :
              IntrinsicH1 data domain hcompact) =
      ∫ point in ball base radius,
        inner ℝ (chart.jangCoordinateFlux data viscosity point
          (coordinateGradientMap (ball base radius) (localGraph function) point)) (gradient test point) := by
  let region := ball base radius
  let compact := closedBall base radius
  let measure := volume.restrict region
  let coefficient := coordinatePrincipal (chart.metricInCoordinates data)
  let density := chart.volumeDensity data
  let gradientMap := (coordinateGradientMap region).comp localGraph
  let testGenerator : EnergyGenerator data domain hcompact :=
    chart.coordinateTestGenerator test htest hsupport
      (htestBall.trans (ball_subset_closedBall.trans htarget)) hdomain
  have hregion : MeasurableSet region := isOpen_ball.measurableSet
  have hclosed : IsCompact compact := isCompact_closedBall base radius
  have hnonempty : compact.Nonempty := ⟨base, mem_closedBall_self hradius.le⟩
  have hcoefficientContinuous : ContinuousOn coefficient compact :=
    fun point hpoint => (chart.inverseMetric_contDiffAt data (htarget hpoint)).continuousAt.continuousWithinAt
  have hdensityContinuous : ContinuousOn density compact := (chart.volumeDensity_continuousOn data).mono htarget
  obtain ⟨ellipticity, hellipticity, hcoercive⟩ :=
    chart.principal_uniformlyElliptic_on_compact data compact hclosed hnonempty htarget
  obtain ⟨rawCoefficientBound, hcoefficientBound⟩ := hclosed.exists_bound_of_continuousOn hcoefficientContinuous
  obtain ⟨rawDensityBound, hdensityBound⟩ := hclosed.exists_bound_of_continuousOn hdensityContinuous
  let coefficientBound := max rawCoefficientBound 0
  let densityBound := max rawDensityBound 0
  have hcoefficientNorm : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ coefficientBound := by
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    exact (hcoefficientBound point (ball_subset_closedBall hpoint)).trans (le_max_left _ _)
  have hdensityNorm : ∀ᵐ point ∂measure, |density point| ≤ densityBound := by
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    apply le_trans _ (le_max_left _ _)
    simpa only [Real.norm_eq_abs] using hdensityBound point (ball_subset_closedBall hpoint)
  have hpositive : ∀ᵐ point ∂measure, ∀ vector : SpatialPoint,
      0 ≤ inner ℝ (coefficient point vector) vector := by
    filter_upwards [ae_restrict_mem hregion] with point hpoint vector
    exact (mul_nonneg hellipticity.le (sq_nonneg _)).trans
      (hcoercive.coercive point (ball_subset_closedBall hpoint) vector)
  have hcoerciveAE : ∀ᵐ point ∂measure, ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector := by
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    exact hcoercive.coercive point (ball_subset_closedBall hpoint)
  have hsymmetric : ∀ᵐ point ∂measure, (coefficient point).IsSymmetric := by
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    exact coordinatePrincipal_symmetric (chart.metricInCoordinates_posDef data (htarget (ball_subset_closedBall hpoint)))
  let localFlux := Jang.weightedViscousFluxL2 coefficient
    ((hcoefficientContinuous.mono ball_subset_closedBall).aestronglyMeasurable hregion)
    density ((hdensityContinuous.mono ball_subset_closedBall).aestronglyMeasurable hregion)
    coefficientBound densityBound (le_max_right _ _) (le_max_right _ _)
    hcoefficientNorm hdensityNorm hpositive viscosity
  have hfluxContinuous : Continuous localFlux :=
    (Jang.weightedViscousFluxL2_lipschitz coefficient
      ((hcoefficientContinuous.mono ball_subset_closedBall).aestronglyMeasurable hregion)
      density ((hdensityContinuous.mono ball_subset_closedBall).aestronglyMeasurable hregion)
      coefficientBound densityBound (le_max_right _ _) (le_max_right _ _)
      hcoefficientNorm hdensityNorm hpositive ellipticity hellipticity hcoerciveAE hsymmetric viscosity).continuous
  have htestGradientContinuous : Continuous (gradient test) := by
    change Continuous (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ test point))
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp (htest.continuous_fderiv (by simp))
  have htestGradientLp : MemLp (gradient test) 2 measure :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hregion hclosed ball_subset_closedBall
      htestGradientContinuous.continuousOn 2
  let testClass := htestGradientLp.toLp (gradient test)
  let coordinateForm := fun value : IntrinsicH1 data domain hcompact => inner ℝ (localFlux (gradientMap value)) testClass
  have hcoordinateContinuous : Continuous coordinateForm :=
    (hfluxContinuous.comp gradientMap.continuous).inner continuous_const
  have hformula (value : IntrinsicH1 data domain hcompact) :
      coordinateForm value = ∫ point in region, inner ℝ
        (chart.jangCoordinateFlux data viscosity point (gradientMap value point)) (gradient test point) := by
    change inner ℝ (localFlux (gradientMap value)) testClass = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Jang.weightedViscousFluxL2_ae coefficient
      ((hcoefficientContinuous.mono ball_subset_closedBall).aestronglyMeasurable hregion)
      density ((hdensityContinuous.mono ball_subset_closedBall).aestronglyMeasurable hregion)
      coefficientBound densityBound (le_max_right _ _) (le_max_right _ _)
      hcoefficientNorm hdensityNorm hpositive viscosity (gradientMap value), htestGradientLp.coeFn_toLp]
      with point hflux htest
    rw [hflux, htest]
    rfl
  have hequal (value : IntrinsicH1 data domain hcompact) :
      jangFluxFunctional data hcompact value testGenerator +
        viscosity * dirichletForm data hcompact value testGenerator = coordinateForm value := by
    refine UniformSpace.Completion.induction_on value (isClosed_eq
      (((jangFluxFunctional_lipschitz data hcompact).continuous.clm_apply continuous_const).add
        (continuous_const.mul ((dirichletForm data hcompact).continuous.clm_apply continuous_const)))
      hcoordinateContinuous) ?_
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
    rw [jangFluxFunctional_coe, EnergyGenerator.jangFluxExtendedFunctional_coe,
      chart.generator_viscousFlux_coordinateTest data hcompact hinterior generator viscosity test htest hsupport
        (htestBall.trans (ball_subset_closedBall.trans htarget)) hdomain, hformula]
    calc
      (∫ point in chart.chart.target, inner ℝ (chart.jangCoordinateFlux data viscosity point
          (gradient (scalar ∘ chart.chart.symm) point)) (gradient test point)) =
        ∫ point in region, inner ℝ (chart.jangCoordinateFlux data viscosity point
          (gradient (scalar ∘ chart.chart.symm) point)) (gradient test point) := by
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
  have hfinal := (hequal function).trans (hformula function)
  exact hfinal

end

end JSPPenrose.ManifoldMixedGraph
