module

public import JSPPenrose.ArtificialSphereTestForm
public import JSPPenrose.IntrinsicLocalSourceTest
public import JSPPenrose.ArtificialSphereOperator

/-!
An actual intrinsic variational equation yields the coordinate equation
on the inner half-ball where the outer H01 graph cutoff equals one.
The source is the metric density times the pullback of the global L2
source. It is constructed as an L2 class using the finite inverse bound.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance sphereWeakPDEMeasurableSpace : MeasurableSpace M := borel M
local instance sphereWeakPDEBorelSpace : BorelSpace M := ⟨rfl⟩

theorem inner_equation_of_intrinsic_variational
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (outerRadius radius : ℝ) (hradii : radius ≤ outerRadius)
    (htarget : closedBall (0 : SpatialPoint) outerRadius ⊆ chart.chart.target)
    (hinside : ∀ point ∈ ball (0 : SpatialPoint) radius ∩ upperHalfSpace 0,
      chart.chart.symm point ∈ domain)
    (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hsupport : HasCompactSupport cutoff) (hsource : tsupport cutoff ⊆ chart.chart.source)
    (hone : ∀ point ∈ ball (0 : SpatialPoint) radius, cutoff (chart.chart.symm point) = 1)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
      H1amb (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace 0))
    (hgenerators : ∀ generator : EnergyGenerator data domain hcompact,
      localGraph generator = restrictAmbientH1
        (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace 0)
        (interiorGeneratorGraph chart cutoff hcutoff hsupport hsource
          (EnergyGenerator.toSmooth data hcompact generator)))
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (closedBall (0 : SpatialPoint) outerRadius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (closedBall (0 : SpatialPoint) outerRadius)) ≤
      measureBound • data.volume)
    (function : IntrinsicH1 data domain hcompact) (source : Lp ℝ 2 data.volume)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      IntrinsicH1.dirichletForm data hcompact function test =
        inner ℝ source (IntrinsicH1.valueMap data hcompact test)) :
    ∃ localSource : L2D (ball (0 : SpatialPoint) radius ∩ upperHalfSpace 0),
      ((localSource : SpatialPoint → ℝ) =ᵐ[volume.restrict
        (ball (0 : SpatialPoint) radius ∩ upperHalfSpace 0)]
          fun point => chart.volumeDensity data point * source (chart.chart.symm point)) ∧
      ∀ test : SpatialPoint → ℝ,
        IsTestFn (ball (0 : SpatialPoint) radius ∩ upperHalfSpace 0) test →
          (∑ column, ∫ point in ball (0 : SpatialPoint) radius ∩ upperHalfSpace 0,
            (∑ row, transposedWeightedInverseMetric (chart.metricInCoordinates data) point row column *
              localGraph function row.succ point) * partialD column test point) =
            ∫ point in ball (0 : SpatialPoint) radius ∩ upperHalfSpace 0, localSource point * test point := by
  let innerRegion := ball (0 : SpatialPoint) radius ∩ upperHalfSpace (0 : SpatialIndex)
  let outerRegion := ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace (0 : SpatialIndex)
  let compact := closedBall (0 : SpatialPoint) outerRadius
  let measure := volume.restrict innerRegion
  let density := chart.volumeDensity data
  let coefficient := coordinatePrincipal (chart.metricInCoordinates data)
  let matrix := transposedWeightedInverseMetric (chart.metricInCoordinates data)
  have hinner : MeasurableSet innerRegion := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace 0)
  have houter : MeasurableSet outerRegion := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace 0)
  have hsubset : innerRegion ⊆ outerRegion := inter_subset_inter_left _ (ball_subset_ball hradii)
  have hcompactSubset : innerRegion ⊆ compact :=
    inter_subset_left.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall hradii))
  have hdominationInner : Measure.map inverse measure ≤ measureBound • data.volume :=
    (Measure.map_mono (Measure.restrict_mono_set volume hcompactSubset) hinverse).trans hdomination
  let pullback := ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdominationInner source
  have hpullback : (pullback : SpatialPoint → ℝ) =ᵐ[measure]
      fun point => source (chart.chart.symm point) := by
    have h := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound hdominationInner source
    filter_upwards [h, ae_restrict_mem hinner] with point hpoint hmember
    rw [hpoint, hinverseEq (hcompactSubset hmember)]
  have hdensity : MemLp density ⊤ measure :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hinner (isCompact_closedBall _ _) hcompactSubset
      ((chart.volumeDensity_continuousOn data).mono htarget) ⊤
  have hproduct : MemLp (fun point => density point * pullback point) 2 measure :=
    hdensity.mul (Lp.memLp pullback)
  let localSource := hproduct.toLp (fun point => density point * pullback point)
  have hlocalSource : (localSource : SpatialPoint → ℝ) =ᵐ[measure]
      fun point => density point * source (chart.chart.symm point) := by
    filter_upwards [hproduct.coeFn_toLp, hpullback] with point hpoint hpull
    rw [hpoint, hpull]
  refine ⟨localSource, hlocalSource, ?_⟩
  intro test htest
  have htestDomain : chart.chart.symm '' tsupport test ⊆ domain := by
    rintro _ ⟨point, hpoint, rfl⟩
    exact hinside point (htest.2.2 hpoint)
  have htestBall : tsupport test ⊆ ball (0 : SpatialPoint) radius :=
    htest.2.2.trans inter_subset_left
  have htargetInnerBall : closedBall (0 : SpatialPoint) radius ⊆ chart.chart.target :=
    (closedBall_subset_closedBall hradii).trans htarget
  let testGenerator : EnergyGenerator data domain hcompact :=
    chart.coordinateTestGenerator test htest.1 htest.2.1
      (htestBall.trans (ball_subset_closedBall.trans htargetInnerBall)) htestDomain
  have hform := dirichletForm_inner_coordinateTest data hcompact chart hinterior outerRadius radius hradii
    htarget cutoff hcutoff hsupport hsource hone localGraph hgenerators test htest htestDomain function
  have hsourceTest := chart.source_inner_coordinateTest data hcompact hinterior 0 radius htargetInnerBall
    source test htest.1 htest.2.1 htestBall htestDomain
  have hsourceIntegral : (∫ point in ball (0 : SpatialPoint) radius,
      density point * source (chart.chart.symm point) * test point) =
      ∫ point in innerRegion, localSource point * test point := by
    calc
      _ = ∫ point in innerRegion, density point * source (chart.chart.symm point) * test point := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_ball.measurableSet inter_subset_left
        intro point hpoint
        rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint.2 (htest.2.2 h)), mul_zero]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hlocalSource] with point hpoint
        rw [hpoint]
  have hvariational : (∫ point in innerRegion, density point *
      inner ℝ (coefficient point (WithLp.toLp 2
        (fun direction : SpatialIndex => localGraph function direction.succ point))) (gradient test point)) =
      ∫ point in innerRegion, localSource point * test point :=
    hform.symm.trans ((hequation testGenerator).trans (hsourceTest.trans hsourceIntegral))
  have hweighted : ContinuousOn (weightedInverseMetric (chart.metricInCoordinates data)) compact := by
    intro point hpoint
    exact (weightedInverseMetric_contDiffAt (chart.metricInCoordinates_contDiffAt data (htarget hpoint))
      (chart.metricInCoordinates_posDef data (htarget hpoint)).det_pos).continuousAt.continuousWithinAt
  have hterm (row column : SpatialIndex) : IntegrableOn (fun point => matrix point row column *
      localGraph function row.succ point * partialD column test point) innerRegion volume := by
    have hentry : ContinuousOn (fun point => matrix point row column) compact :=
      (tensorEntryMap column row).continuous.comp_continuousOn hweighted
    have hpartial : Continuous (partialD column test) := htest.1.continuous_partialD (by simp) column
    have hmultiplier : MemLp (fun point => matrix point row column * partialD column test point)
        2 measure := WeakRegularizedSource.memLp_of_continuousOn_compact hinner
          (isCompact_closedBall _ _) hcompactSubset (hentry.mul hpartial.continuousOn) 2
    have hgraphLp : MemLp (localGraph function row.succ : SpatialPoint → ℝ) 2 measure :=
      (Lp.memLp (localGraph function row.succ)).mono_measure (Measure.restrict_mono_set volume hsubset)
    apply (hgraphLp.integrable_mul hmultiplier).congr
    exact Eventually.of_forall fun point => by
      change localGraph function row.succ point * (matrix point row column * partialD column test point) = _
      ring
  have hpointwise (point : SpatialPoint) : density point *
      inner ℝ (coefficient point (WithLp.toLp 2
        (fun direction : SpatialIndex => localGraph function direction.succ point))) (gradient test point) =
        ∑ row : SpatialIndex, ∑ column : SpatialIndex,
          matrix point row column * localGraph function row.succ point * partialD column test point := by
    simp only [PiLp.inner_apply, Real.inner_apply, coefficient, coordinatePrincipal, Elliptic.matrixCLM_apply,
      PiLp.toLp_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro column _
    simp only [matrix, transposedWeightedInverseMetric, Matrix.transpose_apply,
      weightedInverseMetric, Matrix.smul_apply, smul_eq_mul, density, SmoothCoordinateChart.volumeDensity,
      gradient_coordinate_apply, partialD, partialDerivative, spatialDirection]
    ring
  have hintegral : (∫ point in innerRegion, density point *
      inner ℝ (coefficient point (WithLp.toLp 2
        (fun direction : SpatialIndex => localGraph function direction.succ point))) (gradient test point)) =
      ∑ column : SpatialIndex, ∫ point in innerRegion,
        (∑ row : SpatialIndex, matrix point row column * localGraph function row.succ point) *
          partialD column test point := by
    calc
      _ = ∫ point in innerRegion, ∑ row : SpatialIndex, ∑ column : SpatialIndex,
          matrix point row column * localGraph function row.succ point * partialD column test point :=
        integral_congr_ae (Eventually.of_forall hpointwise)
      _ = ∑ row : SpatialIndex, ∑ column : SpatialIndex, ∫ point in innerRegion,
          matrix point row column * localGraph function row.succ point * partialD column test point := by
        rw [integral_finsetSum _ (fun row _ => integrable_finsetSum _ (fun column _ => hterm row column))]
        apply Finset.sum_congr rfl
        intro row _
        exact integral_finsetSum _ (fun column _ => hterm row column)
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro column _
        rw [← integral_finsetSum _ (fun row _ => hterm row column)]
        apply integral_congr_ae
        exact Eventually.of_forall fun point => by
          change (∑ row : SpatialIndex,
            matrix point row column * localGraph function row.succ point * partialD column test point) =
              (∑ row : SpatialIndex, matrix point row column * localGraph function row.succ point) *
                partialD column test point
          rw [Finset.sum_mul]
  exact hintegral.symm.trans hvariational


theorem exists_sphere_inner_variational_equation
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (radius : ℝ) (hlarge : endChart.radius < radius)
    (center : SpatialPoint) (hcenter : ‖center‖ = radius)
    (hcompact : IsCompact (closure (interior ((endChart.outerTail radius)ᶜ))))
    (function : IntrinsicH1 data (interior ((endChart.outerTail radius)ᶜ)) hcompact)
    (source : Lp ℝ 2 data.volume)
    (hequation : ∀ test : IntrinsicH1 data (interior ((endChart.outerTail radius)ᶜ)) hcompact,
      IntrinsicH1.dirichletForm data hcompact function test =
        inner ℝ source (IntrinsicH1.valueMap data hcompact test)) :
    ∃ chart : SmoothCoordinateChart M, ∃ outerRadius : ℝ,
      0 < outerRadius ∧
      endChart.chart.symm center ∈ chart.chart.source ∧
      chart.chart (endChart.chart.symm center) = 0 ∧
      closedBall (0 : SpatialPoint) outerRadius ⊆ chart.chart.target ∧
      chart.chart.source ⊆ endChart.chart.source ∧
      (∀ point ∈ chart.chart.source,
        point ∈ interior ((endChart.outerTail radius)ᶜ) ↔ 0 < chart.chart point 0) ∧
      (∀ point ∈ chart.chart.target, point 0 = 0 →
        (∀ row, row ≠ 0 → (chart.metricInCoordinates data point)⁻¹ row 0 = 0) ∧
        (∀ column, column ≠ 0 → (chart.metricInCoordinates data point)⁻¹ 0 column = 0)) ∧
      ∃ localGraph : IntrinsicH1 data (interior ((endChart.outerTail radius)ᶜ)) hcompact →L[ℝ]
          H1amb (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace 0),
        (∀ value, localGraph value ∈ H01 (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace 0)) ∧
        ∃ localSource : L2D (ball (0 : SpatialPoint) (outerRadius / 4) ∩ upperHalfSpace 0),
          ((localSource : SpatialPoint → ℝ) =ᵐ[volume.restrict
            (ball (0 : SpatialPoint) (outerRadius / 4) ∩ upperHalfSpace 0)]
              fun point => chart.volumeDensity data point * source (chart.chart.symm point)) ∧
          ∀ test : SpatialPoint → ℝ,
            IsTestFn (ball (0 : SpatialPoint) (outerRadius / 4) ∩ upperHalfSpace 0) test →
              (∑ column, ∫ point in ball (0 : SpatialPoint) (outerRadius / 4) ∩ upperHalfSpace 0,
                (∑ row, transposedWeightedInverseMetric (chart.metricInCoordinates data) point row column *
                  localGraph function row.succ point) * partialD column test point) =
                ∫ point in ball (0 : SpatialPoint) (outerRadius / 4) ∩ upperHalfSpace 0,
                  localSource point * test point := by
  obtain ⟨chart, outerRadius, houterRadius, hcenterSource, hcenterZero, htarget,
      hchartSource, hside, hmixed, cutoff, hcutoff, hsupport, hsource,
      _hcoordinateSupport, hone, _hrange, inverse, hinverse, hinverseEq,
      measureBound, hmeasureBound, hdomination, localGraph, hgenerators, hdirichlet, _hvalue⟩ :=
    exists_sphere_localized_H01_map data endChart radius hlarge center hcenter hcompact
  have hinterior (point : M) (hpoint : point ∈ chart.chart.source) :
      (𝓡∂ 3).IsInteriorPoint point := endChart.source_subset_interior (hchartSource hpoint)
  have hradii : outerRadius / 4 ≤ outerRadius := by linarith
  have hinside (point : SpatialPoint)
      (hpoint : point ∈ ball (0 : SpatialPoint) (outerRadius / 4) ∩ upperHalfSpace 0) :
      chart.chart.symm point ∈ interior ((endChart.outerTail radius)ᶜ) := by
    have hpointTarget : point ∈ chart.chart.target :=
      htarget (closedBall_subset_closedBall hradii (ball_subset_closedBall hpoint.1))
    apply (hside _ (chart.chart.map_target hpointTarget)).mpr
    rw [chart.chart.right_inv hpointTarget]
    exact hpoint.2
  obtain ⟨localSource, hlocalSource, hlocal⟩ :=
    inner_equation_of_intrinsic_variational data hcompact chart hinterior outerRadius (outerRadius / 4)
      hradii htarget hinside cutoff hcutoff hsupport hsource
      (fun point hpoint => hone point (ball_subset_closedBall hpoint)) localGraph hgenerators
      inverse hinverse hinverseEq measureBound hmeasureBound hdomination function source hequation
  exact ⟨chart, outerRadius, houterRadius, hcenterSource, hcenterZero, htarget,
    hchartSource, hside, hmixed, localGraph, hdirichlet, localSource, hlocalSource, hlocal⟩

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
