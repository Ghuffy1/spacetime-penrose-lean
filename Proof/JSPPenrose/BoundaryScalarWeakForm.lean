module

public import JSPPenrose.BoundaryScalarFlux
public import JSPPenrose.HalfSpaceClassicalWeakForm

/-!
A classical scalar equation with homogeneous intrinsic Neumann data gives
the half-space weak equation. Regularity and the equation are required
only over the part of the compact test support in the model half-space.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryPoint

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem integral_scalar_equation_test (center : BoundaryPoint M) (data : SmoothInitialData M)
    (function source : M → ℝ) (test : SpatialPoint → ℝ)
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test)
    (htarget : ∀ point ∈ tsupport test, 0 ≤ point 0 →
      point ∈ (extChartAt (𝓡∂ 3) center.val).target)
    (hfunction : ∀ point ∈ tsupport test, 0 ≤ point 0 →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function
        ((extChartAt (𝓡∂ 3) center.val).symm point))
    (hequation : ∀ point ∈ tsupport test, 0 < point 0 →
      -data.laplacian function ((extChartAt (𝓡∂ 3) center.val).symm point) =
        source ((extChartAt (𝓡∂ 3) center.val).symm point))
    (hneumann : ∀ point : BoundaryPoint M,
      point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source →
      (extChartAt (𝓡∂ 3) center.val) point.val ∈ tsupport test →
        mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = 0) :
    IntegrableOn (fun point =>
      (∑ i, partialDerivative i test point * scalarFlux center data function point i) -
        test point * (Real.sqrt ((metricInBoundaryCoordinates center data point).det) *
          source ((extChartAt (𝓡∂ 3) center.val).symm point)))
      {point : SpatialPoint | 0 < point 0} volume ∧
      (∫ point in {point : SpatialPoint | 0 < point 0},
        (∑ i, partialDerivative i test point * scalarFlux center data function point i) -
          test point * (Real.sqrt ((metricInBoundaryCoordinates center data point).det) *
            source ((extChartAt (𝓡∂ 3) center.val).symm point))) = 0 := by
  apply HalfSpaceClassicalWeakForm.spatial_test_defect_eq_zero 0
    (scalarFlux center data function)
    (fun point => Real.sqrt ((metricInBoundaryCoordinates center data point).det) *
      source ((extChartAt (𝓡∂ 3) center.val).symm point)) test htest hsupport
  · intro point hpoint hnonnegative
    simpa only [range_modelWithCornersEuclideanHalfSpace] using
      scalarFlux_contDiffWithinAt_one center data function
        (htarget point hpoint hnonnegative) (hfunction point hpoint hnonnegative)
  · intro coordinate hcoordinate hzero
    have htargetPoint := htarget coordinate hcoordinate hzero.ge
    let point : BoundaryPoint M :=
      ⟨(extChartAt (𝓡∂ 3) center.val).symm coordinate,
        inverse_coordinate_mem_boundary center htargetPoint hzero⟩
    have hpointSource : point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source := by
      simpa only [extChartAt_source] using
        (extChartAt (𝓡∂ 3) center.val).map_target htargetPoint
    have hchartPoint : (extChartAt (𝓡∂ 3) center.val) point.val = coordinate :=
      (extChartAt (𝓡∂ 3) center.val).right_inv htargetPoint
    have hnormal := (scalarFlux_normal_eq_zero_iff center data function point hpointSource
      ((hfunction coordinate hcoordinate hzero.ge).mdifferentiableAt (by norm_num))).mpr
      (hneumann point hpointSource (hchartPoint.symm ▸ hcoordinate))
    rwa [hchartPoint] at hnormal
  · intro point hpoint hpositive
    rw [spatialDivergence_scalarFlux center data function
      (htarget point hpoint hpositive.le) hpositive (hfunction point hpoint hpositive.le)]
    have heq := hequation point hpoint hpositive
    rw [← heq]
    ring

theorem integral_subtract_neumann_lift_test
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (function lift source : M → ℝ) (test : SpatialPoint → ℝ)
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test)
    (htarget : ∀ point ∈ tsupport test, 0 ≤ point 0 →
      point ∈ (extChartAt (𝓡∂ 3) center.val).target)
    (hfunction : ∀ point ∈ tsupport test, 0 ≤ point 0 →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function
        ((extChartAt (𝓡∂ 3) center.val).symm point))
    (hlift : ∀ point ∈ tsupport test, 0 ≤ point 0 →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 lift
        ((extChartAt (𝓡∂ 3) center.val).symm point))
    (hequation : ∀ point ∈ tsupport test, 0 < point 0 →
      -data.laplacian (fun other => function other - lift other)
          ((extChartAt (𝓡∂ 3) center.val).symm point) =
        source ((extChartAt (𝓡∂ 3) center.val).symm point))
    (hneumann : ∀ point : BoundaryPoint M,
      point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source →
      (extChartAt (𝓡∂ 3) center.val) point.val ∈ tsupport test →
        mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) =
          mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point)) :
    IntegrableOn (fun point =>
      (∑ i, partialDerivative i test point *
        scalarFlux center data (fun other => function other - lift other) point i) -
        test point * (Real.sqrt ((metricInBoundaryCoordinates center data point).det) *
          source ((extChartAt (𝓡∂ 3) center.val).symm point)))
      {point : SpatialPoint | 0 < point 0} volume ∧
      (∫ point in {point : SpatialPoint | 0 < point 0},
        (∑ i, partialDerivative i test point *
          scalarFlux center data (fun other => function other - lift other) point i) -
          test point * (Real.sqrt ((metricInBoundaryCoordinates center data point).det) *
            source ((extChartAt (𝓡∂ 3) center.val).symm point))) = 0 := by
  apply integral_scalar_equation_test center data (fun other => function other - lift other)
    source test htest hsupport htarget
    (fun point hpoint hnonnegative =>
      (hfunction point hpoint hnonnegative).sub (hlift point hpoint hnonnegative)) hequation
  intro point hpointSource hpointSupport
  have hsource : point.val ∈ (extChartAt (𝓡∂ 3) center.val).source := by
    simpa only [extChartAt_source] using hpointSource
  have hzero : (extChartAt (𝓡∂ 3) center.val) point.val 0 = 0 :=
    height_on_boundary center point hpointSource
  have hfirst := hfunction _ hpointSupport hzero.ge
  have hsecond := hlift _ hpointSupport hzero.ge
  rw [(extChartAt (𝓡∂ 3) center.val).left_inv hsource] at hfirst hsecond
  rw [mvfderiv_fun_sub (hfirst.mdifferentiableAt (by norm_num))
    (hsecond.mdifferentiableAt (by norm_num)), _root_.sub_apply,
    hneumann point hpointSource hpointSupport, sub_self]

end

end JSPPenrose.BoundaryPoint
