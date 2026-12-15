module

public import JSPPenrose.ContinuousIntrinsicWeightedForm
public import JSPPenrose.WeightedInteriorCoefficients
public import JSPPenrose.IntrinsicLocalTestForm

/-! The original continuous-coefficient variational form has its actual local coordinate expression. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold Matrix MeasureTheory Metric Set
open ManifoldMixedGraph EllipticPdes.Sobolev
open scoped BigOperators Topology ContDiff Manifold NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance continuousWeightedCoordinateMeasurableSpace : MeasurableSpace M := borel M
local instance continuousWeightedCoordinateBorelSpace : BorelSpace M := ⟨rfl⟩

theorem generator_continuousWeightedForm_coordinateTest (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {domain : Set M} (hcompact : IsCompact (closure domain))
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (generator : EnergyGenerator data domain hcompact)
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test) (hsupport : HasCompactSupport test)
    (htarget : tsupport test ⊆ chart.chart.target) (hdomain : chart.chart.symm '' tsupport test ⊆ domain) :
    coefficient.form hcompact (generator : IntrinsicH1 data domain hcompact)
      ((show EnergyGenerator data domain hcompact from chart.coordinateTestGenerator test htest hsupport htarget hdomain) :
        IntrinsicH1 data domain hcompact) =
      ∫ point in chart.chart.target,
        ∑ row : SpatialIndex, ∑ column : SpatialIndex,
          chart.weightedPrincipal data coefficient.tensor coefficient.weight point row column *
            partialD row ((EnergyGenerator.toSmooth data hcompact generator : M → ℝ) ∘ chart.chart.symm) point *
              partialD column test point := by
  let first : M → ℝ := EnergyGenerator.toSmooth data hcompact generator
  let second := chart.coordinateTestLift test
  have hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first := (EnergyGenerator.toSmooth data hcompact generator).property.1
  have hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ second :=
    chart.coordinateTestLift_contMDiff test htest hsupport htarget
  have hsupportSource : tsupport second ⊆ chart.chart.source := by
    intro point hpoint
    obtain ⟨coordinate, hcoordinate, rfl⟩ := chart.coordinateTestLift_tsupport_subset test hsupport htarget hpoint
    exact chart.chart.map_target (htarget hcoordinate)
  have hzero : ∀ point, point ∉ chart.chart.source → coefficient.density first second point = 0 := by
    intro point hpoint
    have houtside : point ∉ tsupport second := fun h => hpoint (hsupportSource h)
    have hgradient : data.gradient second point = 0 := by
      rw [data.gradient_eq_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp houtside)]
      let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      unfold SmoothInitialData.gradient
      simp only [mvfderiv_zero, map_zero]
    simp only [ContinuousIntrinsicWeightedCoefficient.density, hgradient, map_zero, mul_zero]
  have hdensityContinuous : Continuous (coefficient.density first second) :=
    coefficient.density_continuous hcompact generator
      (chart.coordinateTestGenerator test htest hsupport htarget hdomain)
  have hcontinuous : ContinuousOn (coefficient.density first second ∘ chart.chart.symm) chart.chart.target :=
    hdensityContinuous.comp_continuousOn chart.chart.continuousOn_symm
  rw [coefficient.form_coe]
  change (∫ point, coefficient.density first second point ∂data.volume) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have htransport : (∫ point in chart.chart.source, coefficient.density first second point ∂data.volume) =
      ∫ point in chart.chart.target, chart.volumeDensity data point * coefficient.density first second (chart.chart.symm point) := by
    have h := chart.integral_volumeDensity data hinterior
      (coefficient.density first second ∘ chart.chart.symm)
      (chart.aestronglyMeasurable_coordinateVolume_of_continuousOn data hinterior hcontinuous)
    calc
      _ = ∫ point in chart.chart.source,
          (coefficient.density first second ∘ chart.chart.symm) (chart.chart point) ∂data.volume := by
        apply setIntegral_congr_fun chart.chart.open_source.measurableSet
        intro point hpoint
        simp only [Function.comp_apply, chart.chart.left_inv hpoint]
      _ = _ := h
  rw [htransport]
  apply setIntegral_congr_fun chart.chart.open_target.measurableSet
  intro point hpoint
  have hpair := chart.weightedPrincipal_pairing data coefficient.tensor coefficient.weight first second hfirst hsecond hpoint
  have htestLocal : second ∘ chart.chart.symm =ᶠ[𝓝 point] test := by
    filter_upwards [chart.chart.open_target.mem_nhds hpoint] with other hother
    exact chart.coordinateTestLift_pullback test hother
  change chart.volumeDensity data point * (4 * coefficient.weight (chart.chart.symm point) *
    coefficient.tensor (chart.chart.symm point) (data.gradient first (chart.chart.symm point))
      (data.gradient second (chart.chart.symm point))) = _
  rw [hpair]
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro column _
  have hpartialTest : partialD column (second ∘ chart.chart.symm) point = partialD column test point := by
    unfold partialD
    rw [htestLocal.fderiv_eq]
  rw [hpartialTest]

theorem continuousWeightedForm_open_coordinateTest (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {domain : Set M} (hcompact : IsCompact (closure domain))
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (region compact : Set SpatialPoint) (hregion : MeasurableSet region)
    (hcompactRegion : IsCompact compact) (hsubset : region ⊆ compact)
    (htarget : compact ⊆ chart.chart.target)
    (hmatrixContinuous : ContinuousOn
      (chart.weightedPrincipal data coefficient.tensor coefficient.weight) compact)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb region)
    (hpartial : ∀ (generator : EnergyGenerator data domain hcompact) (direction : SpatialIndex),
      (localGraph (generator : IntrinsicH1 data domain hcompact) direction.succ : SpatialPoint → ℝ)
        =ᵐ[volume.restrict region] partialD direction
          ((EnergyGenerator.toSmooth data hcompact generator : M → ℝ) ∘ chart.chart.symm))
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test) (hsupport : HasCompactSupport test)
    (htestRegion : tsupport test ⊆ region) (hdomain : chart.chart.symm '' tsupport test ⊆ domain)
    (value : IntrinsicH1 data domain hcompact) :
    coefficient.form hcompact value
      ((show EnergyGenerator data domain hcompact from chart.coordinateTestGenerator test htest hsupport
        (htestRegion.trans (hsubset.trans htarget)) hdomain) : IntrinsicH1 data domain hcompact) =
      ∑ row : SpatialIndex, ∑ column : SpatialIndex,
        ∫ point in region, chart.weightedPrincipal data coefficient.tensor coefficient.weight point row column *
          localGraph value row.succ point * partialD column test point := by
  let matrix := chart.weightedPrincipal data coefficient.tensor coefficient.weight
  let testGenerator : EnergyGenerator data domain hcompact := chart.coordinateTestGenerator test htest hsupport
    (htestRegion.trans (hsubset.trans htarget)) hdomain
  let factor (row column : SpatialIndex) (point : SpatialPoint) := matrix point row column * partialD column test point
  have hfactor (row column : SpatialIndex) : MemLp (factor row column) 2 (volume.restrict region) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hregion hcompactRegion
      hsubset (((tensorEntryMap row column).continuous.comp_continuousOn hmatrixContinuous).mul
        (htest.continuous_partialD (by simp) column).continuousOn) 2
  let factorClass (row column : SpatialIndex) := (hfactor row column).toLp (factor row column)
  let component (row : SpatialIndex) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => L2D region) row.succ).comp localGraph
  let coordinateForm := fun input : IntrinsicH1 data domain hcompact =>
    ∑ row : SpatialIndex, ∑ column : SpatialIndex, inner ℝ (component row input) (factorClass row column)
  have hcoordinateContinuous : Continuous coordinateForm := by
    unfold coordinateForm
    fun_prop
  have hformula (input : IntrinsicH1 data domain hcompact) : coordinateForm input =
      ∑ row : SpatialIndex, ∑ column : SpatialIndex,
        ∫ point in region, matrix point row column * localGraph input row.succ point * partialD column test point := by
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro column _
    rw [L2.real_inner_eq_integral]
    apply integral_congr_ae
    filter_upwards [(hfactor row column).coeFn_toLp] with point hpoint
    change localGraph input row.succ point * factorClass row column point = _
    rw [hpoint]
    dsimp only [factor]
    ring
  have hequal (input : IntrinsicH1 data domain hcompact) : coefficient.form hcompact input testGenerator = coordinateForm input := by
    refine UniformSpace.Completion.induction_on input (isClosed_eq (by fun_prop) hcoordinateContinuous) ?_
    intro generator
    rw [chart.generator_continuousWeightedForm_coordinateTest data hcompact hinterior coefficient generator
      test htest hsupport (htestRegion.trans (hsubset.trans htarget)) hdomain, hformula]
    let scalar := (EnergyGenerator.toSmooth data hcompact generator : M → ℝ) ∘ chart.chart.symm
    let integrand := fun point => ∑ row : SpatialIndex, ∑ column : SpatialIndex,
      matrix point row column * partialD row scalar point * partialD column test point
    have hrestrict : (∫ point in chart.chart.target, integrand point) = ∫ point in region, integrand point := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero chart.chart.open_target.measurableSet
        (hsubset.trans htarget)
      intro point hpoint
      have hnotSupport : point ∉ tsupport test := fun h => hpoint.2 (htestRegion h)
      have hzero (column : SpatialIndex) : partialD column test point = 0 := by
        simp only [partialD, fderiv_of_notMem_tsupport ℝ hnotSupport, _root_.zero_apply]
      simp only [integrand, hzero, mul_zero, Finset.sum_const_zero]
    change (∫ point in chart.chart.target, integrand point) = _
    rw [hrestrict]
    have hterm (row column : SpatialIndex) : IntegrableOn
        (fun point => matrix point row column * localGraph generator row.succ point * partialD column test point)
        region volume := by
      apply ((Lp.memLp (localGraph generator row.succ)).integrable_mul (hfactor row column)).congr
      exact Eventually.of_forall fun point => by simp only [Pi.mul_apply, factor]; ring
    calc
      (∫ point in region, integrand point) =
          ∫ point in region, ∑ row : SpatialIndex, ∑ column : SpatialIndex,
            matrix point row column * localGraph generator row.succ point * partialD column test point := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr (hpartial generator)] with point hpoint
        apply Finset.sum_congr rfl
        intro row _
        apply Finset.sum_congr rfl
        intro column _
        rw [hpoint row]
      _ = _ := by
        rw [integral_finsetSum Finset.univ (fun row _ =>
          integrable_finsetSum Finset.univ (fun column _ => hterm row column))]
        apply Finset.sum_congr rfl
        intro row _
        exact integral_finsetSum Finset.univ (fun column _ => hterm row column)
  exact (hequal value).trans (hformula value)


end

end JSPPenrose.SmoothCoordinateChart
