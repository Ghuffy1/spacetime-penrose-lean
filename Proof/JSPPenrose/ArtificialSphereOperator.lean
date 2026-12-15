module

public import JSPPenrose.ArtificialSphereShear
public import JSPPenrose.ShearedScalarCoefficientData

/-!
A smooth artificial-sphere chart supplies an actual uniformly elliptic
operator with Lipschitz reflected coefficients. Its principal coefficient
agrees with the reflected weighted inverse metric on the whole coordinate
ball, and with the metric on the upper side used by the Dirichlet graph.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold Matrix Metric Set
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity
open JSPPenrose.NeumannReflection

namespace JSPPenrose.SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_reflected_operator_on_ball
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (radius : ℝ) (hradius : 0 ≤ radius)
    (htarget : closedBall (0 : SpatialPoint) radius ⊆ chart.chart.target)
    (hmixed : ∀ point ∈ chart.chart.target, point 0 = 0 →
      (∀ row, row ≠ 0 → (chart.metricInCoordinates data point)⁻¹ row 0 = 0) ∧
      (∀ column, column ≠ 0 → (chart.metricInCoordinates data point)⁻¹ 0 column = 0)) :
    let metric := chart.metricInCoordinates data
    ∃ extension : TensorField, ∃ operator : FullEllipticOp 3,
      Nonempty (IsLipCoeff operator.toEllipticCoeff) ∧
      operator.a = reflectedMatrix 0 extension ∧
      operator.b = (fun _ _ => 0) ∧ operator.c = (fun _ => 0) ∧
      (∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace 0,
        extension point = transposedWeightedInverseMetric metric point) ∧
      (∀ point ∈ ball (0 : SpatialPoint) radius,
        operator.a point = reflectedMatrix 0 (transposedWeightedInverseMetric metric) point) ∧
      ∀ smaller middle, 0 ≤ smaller → smaller < middle → middle < radius →
        Nonempty (BoundaryH3.BoundaryThirdDerivativeCoefficients operator 0 smaller middle) := by
  dsimp only
  let metric := chart.metricInCoordinates data
  apply exists_reflected_operator_of_smooth_halfBall_metric metric 0 (by rfl) radius hradius
  · intro point hpoint
    exact (chart.metricInCoordinates_contDiffAt data (htarget hpoint.1)).contDiffWithinAt
  · intro point hpoint
    exact chart.metricInCoordinates_posDef data (htarget hpoint.1)
  · intro row column hparity point hpoint hface
    have hzero := hmixed point (htarget hpoint) hface
    change Real.sqrt (metric point).det * (metric point)⁻¹ column row = 0
    by_cases hrow : row = 0
    · have hcolumn : column ≠ 0 := by
        intro hcolumn
        exact hparity (iff_of_true hrow hcolumn)
      subst row
      rw [hzero.1 column hcolumn, mul_zero]
    · have hcolumn : column = 0 := by
        by_contra hcolumn
        exact hparity (iff_of_false hrow hcolumn)
      subst column
      rw [hzero.2 row hrow, mul_zero]

end JSPPenrose.SmoothCoordinateChart

namespace JSPPenrose.ArtificialSphereCoordinates

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_sphere_reflected_operator
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (radius : ℝ) (hlarge : endChart.radius < radius)
    (center : SpatialPoint) (hcenter : ‖center‖ = radius) :
    ∃ chart : SmoothCoordinateChart M, ∃ coordinateRadius : ℝ,
      0 < coordinateRadius ∧
      endChart.chart.symm center ∈ chart.chart.source ∧
      chart.chart (endChart.chart.symm center) = 0 ∧
      closedBall (0 : SpatialPoint) coordinateRadius ⊆ chart.chart.target ∧
      chart.chart.source ⊆ endChart.chart.source ∧
      (∀ point ∈ chart.chart.source,
        point ∈ interior ((endChart.outerTail radius)ᶜ) ↔ 0 < chart.chart point 0) ∧
      (∀ point ∈ chart.chart.source,
        ‖endChart.chart point‖ = radius ↔ chart.chart point 0 = 0) ∧
      ∃ extension : TensorField, ∃ operator : FullEllipticOp 3,
        Nonempty (IsLipCoeff operator.toEllipticCoeff) ∧
        operator.a = reflectedMatrix 0 extension ∧
        operator.b = (fun _ _ => 0) ∧ operator.c = (fun _ => 0) ∧
        (∀ point ∈ closedBall (0 : SpatialPoint) coordinateRadius ∩ closedUpperHalfSpace 0,
          extension point = transposedWeightedInverseMetric (chart.metricInCoordinates data) point) ∧
        (∀ point ∈ ball (0 : SpatialPoint) coordinateRadius,
          operator.a point = reflectedMatrix 0
            (transposedWeightedInverseMetric (chart.metricInCoordinates data)) point) ∧
        ∀ smaller middle, 0 ≤ smaller → smaller < middle → middle < coordinateRadius →
          Nonempty (BoundaryH3.BoundaryThirdDerivativeCoefficients operator 0 smaller middle) := by
  obtain ⟨chart, coordinateRadius, hcoordinateRadius, hcenterSource, hcenterZero,
      htarget, hchartSource, hside, hface, hmixed⟩ :=
    exists_orthogonalized_sphere_chart data endChart radius hlarge center hcenter
  obtain ⟨extension, operator, hlipschitz, hprincipal, htransport, hzeroth,
      hextension, hlocal, hderivative⟩ :=
    chart.exists_reflected_operator_on_ball data coordinateRadius hcoordinateRadius.le htarget hmixed
  exact ⟨chart, coordinateRadius, hcoordinateRadius, hcenterSource, hcenterZero,
    htarget, hchartSource, hside, hface, extension, operator, hlipschitz, hprincipal,
    htransport, hzeroth, hextension, hlocal, hderivative⟩

end JSPPenrose.ArtificialSphereCoordinates
