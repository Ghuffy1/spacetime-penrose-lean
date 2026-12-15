module

public import JSPPenrose.ShearedScalarCoefficientData
public import JSPPenrose.LiftedShearedScalarFirstJet
public import JSPPenrose.ShearedScalarSourceGeometry

/-!
The extension supplied by the fixed sheared coefficient construction
inherits the local one-sided C2 data used by the scalar bootstrap.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryPoint

noncomputable section

open Filter Manifold Matrix MeasureTheory Metric Set
open scoped Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity
open NeumannReflection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem sheared_extension_local_regular_and_mixed
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0
      (BoundaryShear.boundaryCoefficient 0 (fun point => (metricInBoundaryCoordinates center data point)⁻¹)))
    (hforward : ContDiffOn ℝ ∞ change change.source)
    (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    (hshear : ContDiffOn ℝ ∞ (BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)) change.source)
    (hmaps : MapsTo change (change.source ∩ range (𝓡∂ 3))
      (extChartAt (𝓡∂ 3) center.val).target)
    (base : SpatialPoint) {middleRadius sourceRadius outerRadius : ℝ}
    (hmiddle : middleRadius < outerRadius) (hsourceRadius : sourceRadius < outerRadius)
    (hsource : closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex) ⊆ change.source)
    (extension : TensorField)
    (hextension : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      extension point = transposedWeightedInverseMetric
        (BoundaryShear.pulledBackMetric 0
          (BoundaryShear.boundaryCoefficient 0
            (fun other => (metricInBoundaryCoordinates center data other)⁻¹))
          (metricInBoundaryCoordinates center data)) point) :
    (∀ row column, ∀ point ∈ closedBall base middleRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 2 (fun other => extension other row column)
        (closedUpperHalfSpace (0 : SpatialIndex)) point) ∧
    (∀ row column, ¬(row = 0 ↔ column = 0) →
      ∀ point ∈ ball base sourceRadius, point 0 = 0 → extension point row column = 0) := by
  let shear := BoundaryShear.boundaryCoefficient 0
    (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
  let metric := BoundaryShear.pulledBackMetric 0 shear (metricInBoundaryCoordinates center data)
  let compact := closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  have hregular (point : SpatialPoint) (hpoint : point ∈ compact) : ContDiffAt ℝ ∞ shear point :=
    (hshear point (hsource hpoint)).contDiffAt (change.open_source.mem_nhds (hsource hpoint))
  have htarget (point : SpatialPoint) (hpoint : point ∈ compact) :
      BoundaryShear.shearMap 0 shear point ∈ (extChartAt (𝓡∂ 3) center.val).target := by
    rw [← hformula]
    apply hmaps
    refine ⟨hsource hpoint, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hpoint.2
  have hmetric (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ ∞ metric (closedUpperHalfSpace (0 : SpatialIndex)) point := by
    have h := pulledBackBoundaryMetric_contDiffWithinAt center data shear
      (BoundaryShear.boundaryCoefficient_normal 0 _) (hregular point hpoint) (htarget point hpoint)
    simpa only [range_modelWithCornersEuclideanHalfSpace, closedUpperHalfSpace] using h
  have hpositive (point : SpatialPoint) (hpoint : point ∈ compact) : (metric point).PosDef :=
    pulledBackBoundaryMetric_posDef center data shear (htarget point hpoint)
      (BoundaryShear.shearDerivative_injective_of_chart shear change hformula hforward hinverse
        (hsource hpoint) ((hregular point hpoint).differentiableAt (by simp)))
  constructor
  · intro row column point hpoint
    have hpointOuter : point ∈ compact :=
      ⟨closedBall_subset_closedBall hmiddle.le hpoint.1, hpoint.2⟩
    have hweighted := weightedInverseMetric_contDiffWithinAt (hmetric point hpointOuter)
      (hpositive point hpointOuter).det_pos
    have hentry : ContDiffWithinAt ℝ 2
        (fun other => transposedWeightedInverseMetric metric other row column)
        (closedUpperHalfSpace (0 : SpatialIndex)) point := by
      change ContDiffWithinAt ℝ 2 (fun other => weightedInverseMetric metric other column row)
        (closedUpperHalfSpace (0 : SpatialIndex)) point
      exact ((tensorEntryMap column row).contDiff.contDiffAt.comp_contDiffWithinAt point hweighted).of_le
        (by norm_num)
    have hequal : (fun other => extension other row column)
        =ᶠ[𝓝[closedUpperHalfSpace (0 : SpatialIndex)] point]
          (fun other => transposedWeightedInverseMetric metric other row column) := by
      have hnear : ball base outerRadius ∈ 𝓝[closedUpperHalfSpace (0 : SpatialIndex)] point :=
        mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (closedBall_subset_ball hmiddle hpoint.1))
      filter_upwards [hnear, self_mem_nhdsWithin] with other hball hhalf
      exact congrArg (fun matrix : CovariantTensor => matrix row column)
        (hextension other ⟨ball_subset_closedBall hball, hhalf⟩)
    exact hentry.congr_of_eventuallyEq_of_mem hequal hpoint.2
  · intro row column hparity point hpoint hzero
    have hpointOuter : point ∈ compact := by
      refine ⟨ball_subset_closedBall (ball_subset_ball hsourceRadius.le hpoint), ?_⟩
      change 0 ≤ point 0
      exact hzero.ge
    have htargetPoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target := by
      have h := htarget point hpointOuter
      rwa [BoundaryShear.shearMap_fix_interface 0 shear point hzero] at h
    have hmixed := BoundaryShear.actual_pulledBackMetric_inverse_mixed_zero 0
      (metricInBoundaryCoordinates center data) hzero (metricInBoundaryCoordinates_posDef center data htargetPoint)
    rw [hextension point hpointOuter]
    change Real.sqrt (metric point).det * (metric point)⁻¹ column row = 0
    by_cases hrow : row = 0
    · have hcolumn : column ≠ 0 := by
        intro hcolumn
        exact hparity (iff_of_true hrow hcolumn)
      subst row
      rw [hmixed.1 column hcolumn, mul_zero]
    · have hcolumn : column = 0 := by
        by_contra hcolumn
        exact hparity (iff_of_false hrow hcolumn)
      subst column
      rw [hmixed.2 row hrow, mul_zero]

set_option maxHeartbeats 1800000 in
theorem exists_uniform_lifted_sheared_scalar_firstJet_of_smooth_data
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0
      (BoundaryShear.boundaryCoefficient 0 (fun point => (metricInBoundaryCoordinates center data point)⁻¹)))
    (hforward : ContDiffOn ℝ ∞ change change.source)
    (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    (hshear : ContDiffOn ℝ ∞ (BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)) change.source)
    (hmaps : MapsTo change (change.source ∩ range (𝓡∂ 3))
      (extChartAt (𝓡∂ 3) center.val).target)
    (cutoff : SpatialPoint → ℝ) (hcutoff : ContDiff ℝ 2 cutoff)
    (hsupport : HasCompactSupport cutoff)
    (hcutoffSource : tsupport cutoff ∩ range (𝓡∂ 3) ⊆ change.source)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerNonzero : ∀ point, regularizer point ≠ 0)
    (base : SpatialPoint) (hbase : base 0 = 0)
    {radius h3Radius middleRadius sourceRadius outerRadius : ℝ}
    (hradius : 0 < radius) (hfirst : radius < h3Radius) (hsecond : h3Radius < middleRadius)
    (hthird : middleRadius < sourceRadius) (hfourth : sourceRadius < outerRadius)
    (hone : ∀ point ∈ closedBall base outerRadius, 0 ≤ point 0 → cutoff point = 1) :
    let shear := BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
    let parametrization := shearParametrization center shear
    ∃ constant ≥ (0 : ℝ), ∀ (function : M → ℝ) (scale bound : ℝ),
      0 ≤ bound → |scale| ≤ 1 → scale ≠ 0 →
      (∀ point ∈ tsupport cutoff, 0 ≤ point 0 →
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (parametrization point)) →
      (∀ point ∈ tsupport cutoff, 0 < point 0 →
        -data.laplacian function (parametrization point) =
          data.regularizedLaplacianSource (fun other => function other + scale * lift other)
            drift (fun other => scale * regularizer other) (fun other => scale * forcing other)
            (parametrization point) + scale * data.laplacian lift (parametrization point)) →
      (∀ point : BoundaryPoint M, point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source →
        (extChartAt (𝓡∂ 3) center.val) point.val ∈ tsupport cutoff →
          mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = 0) →
      (∀ point ∈ tsupport cutoff, 0 ≤ point 0 → |function (parametrization point)| ≤ bound) →
      (∀ point ∈ closedBall base radius ∩ range (𝓡∂ 3),
        ‖scalarFirstJetWithin (closedBall base radius ∩ range (𝓡∂ 3))
          (function ∘ parametrization) point‖ ≤ constant * (1 + bound)) ∧
      ∀ first ∈ closedBall base radius ∩ range (𝓡∂ 3),
        ∀ last ∈ closedBall base radius ∩ range (𝓡∂ 3),
          dist (fderivWithin ℝ (function ∘ parametrization)
              (closedBall base radius ∩ range (𝓡∂ 3)) first)
            (fderivWithin ℝ (function ∘ parametrization)
              (closedBall base radius ∩ range (𝓡∂ 3)) last) ≤
            constant * (1 + bound) * dist first last ^ (1 / 2 : ℝ) := by
  dsimp only
  let shear := BoundaryShear.boundaryCoefficient 0
    (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
  let metric := BoundaryShear.pulledBackMetric 0 shear (metricInBoundaryCoordinates center data)
  let outerCompact := closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  have hsourceRadius : 0 < sourceRadius := ((hradius.trans hfirst).trans hsecond).trans hthird
  have houterRadius : 0 < outerRadius := hsourceRadius.trans hfourth
  have houterSupport (point : SpatialPoint) (hpoint : point ∈ closedBall base outerRadius)
      (hnonnegative : 0 ≤ point 0) : point ∈ tsupport cutoff := by
    apply subset_tsupport cutoff
    change cutoff point ≠ 0
    rw [hone point hpoint hnonnegative]
    exact one_ne_zero
  have hsource : outerCompact ⊆ change.source := by
    intro point hpoint
    apply hcutoffSource
    refine ⟨houterSupport point hpoint.1 hpoint.2, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0 ≤ point 0
    exact hpoint.2
  have hnonempty : (tsupport cutoff ∩ range (𝓡∂ 3)).Nonempty := by
    refine ⟨base, houterSupport base (mem_closedBall_self houterRadius.le) hbase.ge, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hbase.ge
  have hsourceInner : closedBall base sourceRadius ∩ closedUpperHalfSpace (0 : SpatialIndex) ⊆
      change.source := by
    intro point hpoint
    exact hsource ⟨closedBall_subset_closedBall hfourth.le hpoint.1, hpoint.2⟩
  obtain ⟨extension, operator, hoperator, hprincipal, htransport, hzeroth,
      hextension, _hoperatorLocal, _hthirdCoefficients⟩ :=
    exists_sheared_reflected_operator_and_boundary_coefficients center data change hformula hforward hinverse
      hshear hmaps base hbase outerRadius houterRadius.le hsource
  obtain ⟨hoperator⟩ := hoperator
  obtain ⟨hextensionRegular, hmixed⟩ := sheared_extension_local_regular_and_mixed
    center data change hformula hforward hinverse hshear hmaps base (hthird.trans hfourth) hfourth
    hsource extension hextension
  obtain ⟨ellipticity, hellipticity, coefficientBound, hboundNonnegative,
      hinverseMetric, hweight, hcoordinateRegularizer, hcoordinateForcing,
      hcoordinateRegularizerNonzero, hcoercive, hbounds⟩ :=
    exists_sheared_source_coefficients_of_smooth_data center data change hformula hforward hinverse
      hshear hmaps base hbase sourceRadius hsourceRadius.le hsourceInner
      drift regularizer forcing lift hdrift hregularizer hforcing hlift hregularizerNonzero
  have hextensionFormula (point : SpatialPoint) (hpoint : point ∈ ball base outerRadius)
      (hnonnegative : 0 ≤ point 0) (row column : SpatialIndex) :
      extension point row column = weightedInverseMetric metric point column row := by
    have h := congrArg (fun matrix : CovariantTensor => matrix row column)
      (hextension point ⟨ball_subset_closedBall hpoint, hnonnegative⟩)
    simpa only [transposedWeightedInverseMetric, Matrix.transpose_apply] using h
  exact exists_uniform_lifted_sheared_scalar_firstJet center data change hformula hforward hinverse
    hshear hmaps cutoff hcutoff hsupport hcutoffSource hnonempty drift regularizer forcing lift
    hdrift.continuous hregularizer.continuous hforcing.continuous hlift base hbase
    hradius hfirst hsecond hthird hfourth hone extension operator hoperator hprincipal htransport hzeroth
    hextensionFormula hextensionRegular hmixed ellipticity coefficientBound hellipticity hboundNonnegative
    hinverseMetric hweight hcoordinateRegularizer hcoordinateForcing hcoordinateRegularizerNonzero hcoercive
    (fun point hpoint => (hbounds point hpoint).1)
    (fun point hpoint => (hbounds point hpoint).2.1)
    (fun point hpoint => (hbounds point hpoint).2.2.1)
    (fun point hpoint => (hbounds point hpoint).2.2.2.1)
    (fun point hpoint => (hbounds point hpoint).2.2.2.2.1)
    (fun point hpoint => (hbounds point hpoint).2.2.2.2.2.1)
    (fun point hpoint => (hbounds point hpoint).2.2.2.2.2.2.1)
    (fun point hpoint => (hbounds point hpoint).2.2.2.2.2.2.2)

end

end JSPPenrose.BoundaryPoint
