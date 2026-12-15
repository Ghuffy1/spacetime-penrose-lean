module

public import JSPPenrose.ArtificialSphereSemilinearSource
public import JSPPenrose.ArtificialSphereWeakPDE
public import JSPPenrose.ArtificialDirichletInnerVariational

/-!
The stronger artificial-sphere assembly retains the value and semilinear
source representatives of the same completed graph used in the reflected
local weak equation. Cutoff, graph, measure, and operator data are chosen
before the intrinsic function.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance strongSphereMeasurableSpace : MeasurableSpace M := borel M
local instance strongSphereBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_sphere_semilinear_weak_solution_data
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (radius : ℝ) (hlarge : endChart.radius < radius)
    (center : SpatialPoint) (hcenter : ‖center‖ = radius)
    (hcompact : IsCompact (closure (interior ((endChart.outerTail radius)ᶜ))))
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift) :
    let domain := interior ((endChart.outerTail radius)ᶜ)
    ∃ chart : SmoothCoordinateChart M, ∃ outerRadius : ℝ,
      0 < outerRadius ∧
      endChart.chart.symm center ∈ chart.chart.source ∧
      chart.chart (endChart.chart.symm center) = 0 ∧
      closedBall (0 : SpatialPoint) outerRadius ⊆ chart.chart.target ∧
      chart.chart.source ⊆ endChart.chart.source ∧
      (∀ point ∈ chart.chart.source, point ∈ domain ↔ 0 < chart.chart point 0) ∧
      (∀ point ∈ chart.chart.target, point 0 = 0 →
        (∀ row, row ≠ 0 → (chart.metricInCoordinates data point)⁻¹ row 0 = 0) ∧
        (∀ column, column ≠ 0 → (chart.metricInCoordinates data point)⁻¹ 0 column = 0)) ∧
      ∃ cutoff : M → ℝ,
      ∃ hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff,
      ∃ hsupport : HasCompactSupport cutoff,
      ∃ hsource : tsupport cutoff ⊆ chart.chart.source,
        chart.chart '' tsupport cutoff ⊆ closedBall (0 : SpatialPoint) (outerRadius / 2) ∧
        (∀ point ∈ closedBall (0 : SpatialPoint) (outerRadius / 4),
          cutoff (chart.chart.symm point) = 1) ∧
        ∃ inverse : SpatialPoint → M, ∃ hinverse : Measurable inverse,
          EqOn inverse chart.chart.symm (closedBall (0 : SpatialPoint) outerRadius) ∧
          ∃ measureBound : ℝ≥0∞, ∃ hmeasureBound : measureBound ≠ ⊤,
            Measure.map inverse (volume.restrict (closedBall (0 : SpatialPoint) outerRadius)) ≤
              measureBound • data.volume ∧
        ∃ localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
            H1amb (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace 0),
          (∀ generator : EnergyGenerator data domain hcompact,
            localGraph generator = restrictAmbientH1
              (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace 0)
              (interiorGeneratorGraph chart cutoff hcutoff hsupport hsource
                (EnergyGenerator.toSmooth data hcompact generator))) ∧
          (∀ value, localGraph value ∈ H01
            (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace 0)) ∧
          (∀ value, (localGraph value 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict
            (ball (0 : SpatialPoint) (outerRadius / 4) ∩ upperHalfSpace 0)]
              (IntrinsicH1.valueMap data hcompact value : M → ℝ) ∘ chart.chart.symm) ∧
          ∃ matrixExtension : TensorField, ∃ operator : FullEllipticOp 3,
            Nonempty (IsLipCoeff operator.toEllipticCoeff) ∧
            operator.a = reflectedMatrix 0 matrixExtension ∧
            operator.b = (fun _ _ => 0) ∧ operator.c = (fun _ => 0) ∧
            (∀ point ∈ closedBall (0 : SpatialPoint) outerRadius ∩ closedUpperHalfSpace 0,
              matrixExtension point = transposedWeightedInverseMetric (chart.metricInCoordinates data) point) ∧
            (∀ point ∈ ball (0 : SpatialPoint) outerRadius,
              operator.a point = reflectedMatrix 0
                (transposedWeightedInverseMetric (chart.metricInCoordinates data)) point) ∧
            (∀ smaller middle, 0 ≤ smaller → smaller < middle → middle < outerRadius →
              Nonempty (BoundaryH3.BoundaryThirdDerivativeCoefficients operator 0 smaller middle)) ∧
            ∀ function : IntrinsicH1 data domain hcompact,
              (∀ test : IntrinsicH1 data domain hcompact,
                IntrinsicH1.dirichletForm data hcompact function test =
                  inner ℝ (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
                    hdrift hregularizer hforcing hlift function) (IntrinsicH1.valueMap data hcompact test)) →
              ∃ localSource : L2D (ball (0 : SpatialPoint) (outerRadius / 4) ∩ upperHalfSpace 0),
                ((localSource : SpatialPoint → ℝ) =ᵐ[volume.restrict
                  (ball (0 : SpatialPoint) (outerRadius / 4) ∩ upperHalfSpace 0)]
                    fun point => chart.volumeDensity data point *
                      (drift (chart.chart.symm point) * RegularizedNorm.metricValue
                        (coordinatePrincipal (chart.metricInCoordinates data) point)
                        (WithLp.toLp 2 (fun direction : SpatialIndex => localGraph function direction.succ point) +
                          gradient (lift ∘ chart.chart.symm) point)
                        (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point))) ∧
                let innerRegion := ball (0 : SpatialPoint) (outerRadius / 4) ∩ upperHalfSpace (0 : SpatialIndex)
                let hinner : MeasurableSet innerRegion :=
                  isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace 0)
                let restricted := restrictHalfBallGraph 0 outerRadius (outerRadius / 4) (localGraph function)
                ∃ extension : H1amb (ball (0 : SpatialPoint) (outerRadius / 4)),
                  ∃ extendedSource : L2D (ball (0 : SpatialPoint) (outerRadius / 4)),
                    IsLocalWeakSolution operator (ball (0 : SpatialPoint) (outerRadius / 4))
                      extension extendedSource ∧
                    ((extension 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball (0 : SpatialPoint) (outerRadius / 4))]
                      oddScalar 0 (extendL2 hinner (restricted 0))) ∧
                    (∀ direction, (extension direction.succ : SpatialPoint → ℝ)
                      =ᵐ[volume.restrict (ball (0 : SpatialPoint) (outerRadius / 4))]
                        oddGradient 0 (fun index => extendL2 hinner (restricted index.succ)) direction) ∧
                    ((extendedSource : SpatialPoint → ℝ)
                      =ᵐ[volume.restrict (ball (0 : SpatialPoint) (outerRadius / 4))]
                        signedExtension 0 (-1) (extendL2 hinner localSource)) := by
  dsimp only
  obtain ⟨chart, outerRadius, houterRadius, hcenterSource, hcenterZero, htarget,
      hchartSource, hside, hmixed, cutoff, hcutoff, hsupport, hsource,
      hcoordinateSupport, hone, inverse, hinverse, hinverseEq, measureBound, hmeasureBound,
      hdomination, localGraph, hgenerators, hgraph, hvalue, _hpartials, hsemilinear⟩ :=
    exists_sphere_semilinear_data data endChart radius hlarge center hcenter hcompact
      drift regularizer forcing lift hdrift hregularizer hforcing hlift
  obtain ⟨matrixExtension, operator, hlipschitz, hprincipal, htransport, hzeroth,
      hmatrix, hlocalPrincipal, hcoefficients⟩ :=
    chart.exists_reflected_operator_on_ball data outerRadius houterRadius.le htarget hmixed
  have hradii : outerRadius / 4 ≤ outerRadius := by linarith
  have hinner : MeasurableSet (ball (0 : SpatialPoint) (outerRadius / 4) ∩ upperHalfSpace 0) :=
    isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace 0)
  have hinterior (point : M) (hpoint : point ∈ chart.chart.source) :
      (𝓡∂ 3).IsInteriorPoint point := endChart.source_subset_interior (hchartSource hpoint)
  have hinside (point : SpatialPoint)
      (hpoint : point ∈ ball (0 : SpatialPoint) (outerRadius / 4) ∩ upperHalfSpace 0) :
      chart.chart.symm point ∈ interior ((endChart.outerTail radius)ᶜ) := by
    have hpointTarget : point ∈ chart.chart.target :=
      htarget (closedBall_subset_closedBall hradii (ball_subset_closedBall hpoint.1))
    apply (hside _ (chart.chart.map_target hpointTarget)).mpr
    rw [chart.chart.right_inv hpointTarget]
    exact (show (0 : ℝ) < point (0 : SpatialIndex) from hpoint.2)
  refine ⟨chart, outerRadius, houterRadius, hcenterSource, hcenterZero, htarget,
    hchartSource, hside, hmixed, cutoff, hcutoff, hsupport, hsource, hcoordinateSupport, hone,
    inverse, hinverse, hinverseEq, measureBound, hmeasureBound, hdomination, localGraph,
    hgenerators, hgraph, hvalue, matrixExtension, operator, hlipschitz, hprincipal,
    htransport, hzeroth, hmatrix, hlocalPrincipal, hcoefficients, ?_⟩
  intro function hequation
  let source := IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
    hdrift hregularizer hforcing hlift function
  obtain ⟨localSource, hsourceRepresentative, hlocal⟩ :=
    inner_equation_of_intrinsic_variational data hcompact chart hinterior outerRadius (outerRadius / 4)
      hradii htarget hinside cutoff hcutoff hsupport hsource
      (fun point hpoint => hone point (ball_subset_closedBall hpoint)) localGraph hgenerators
      inverse hinverse hinverseEq measureBound hmeasureBound hdomination function source hequation
  have hsourceFormula : (localSource : SpatialPoint → ℝ) =ᵐ[volume.restrict
      (ball (0 : SpatialPoint) (outerRadius / 4) ∩ upperHalfSpace 0)]
      fun point => chart.volumeDensity data point *
        (drift (chart.chart.symm point) * RegularizedNorm.metricValue
          (coordinatePrincipal (chart.metricInCoordinates data) point)
          (WithLp.toLp 2 (fun direction : SpatialIndex => localGraph function direction.succ point) +
            gradient (lift ∘ chart.chart.symm) point)
          (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point)) := by
    filter_upwards [hsourceRepresentative, hsemilinear function] with point hsourcePoint hformula
    rw [hsourcePoint, hformula]
  have hmatrixLocal : ∀ test : SpatialPoint → ℝ,
      IsTestFn (ball (0 : SpatialPoint) (outerRadius / 4) ∩ upperHalfSpace 0) test →
        (∑ column, ∫ point in ball (0 : SpatialPoint) (outerRadius / 4) ∩ upperHalfSpace 0,
          (∑ row, matrixExtension point row column * localGraph function row.succ point) *
            partialD column test point) =
          ∫ point in ball (0 : SpatialPoint) (outerRadius / 4) ∩ upperHalfSpace 0,
            localSource point * test point := by
    intro test htest
    calc
      _ = ∑ column, ∫ point in ball (0 : SpatialPoint) (outerRadius / 4) ∩ upperHalfSpace 0,
          (∑ row, transposedWeightedInverseMetric (chart.metricInCoordinates data) point row column *
            localGraph function row.succ point) * partialD column test point := by
        apply Finset.sum_congr rfl
        intro column _
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hinner] with point hpoint
        have hpointClosed : point ∈ closedUpperHalfSpace (0 : SpatialIndex) := by
          change (0 : ℝ) ≤ point (0 : SpatialIndex)
          exact (show (0 : ℝ) < point (0 : SpatialIndex) from hpoint.2).le
        rw [hmatrix point ⟨closedBall_subset_closedBall hradii (ball_subset_closedBall hpoint.1), hpointClosed⟩]
      _ = _ := hlocal test htest
  obtain ⟨extension, extendedSource, hsolution, hextensionValue, hextensionGradient, hextensionSource⟩ :=
    odd_inner_isLocalWeakSolution_of_variational 0 hradii matrixExtension operator hprincipal htransport hzeroth
      (localGraph function) (hgraph function) localSource hmatrixLocal
  exact ⟨localSource, hsourceFormula, extension, extendedSource, hsolution,
    hextensionValue, hextensionGradient, hextensionSource⟩

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
