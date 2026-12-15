module

public import JSPPenrose.InteriorConnectivity

/-!
The original boundary normal is the initial tangent of a curve entering
the interior component containing the selected asymptotic end.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem boundary_chart_line_mem_range (point : BoundaryPoint M) (vector : SpatialTangent point.val)
    (hinward : 0 ≤ mvfderiv (I := 𝓡∂ 3) (BoundaryPoint.height point) point.val vector)
    {parameter : ℝ} (hparameter : 0 ≤ parameter) :
    extChartAt (𝓡∂ 3) point.val point.val + parameter •
      mvfderiv (I := 𝓡∂ 3) (extChartAt (𝓡∂ 3) point.val) point.val vector ∈ range (𝓡∂ 3) := by
  have hzero := BoundaryPoint.height_on_boundary point point
    (mem_chart_source (EuclideanHalfSpace 3) point.val)
  have hdirection : 0 ≤ (mvfderiv (I := 𝓡∂ 3) (extChartAt (𝓡∂ 3) point.val)
      point.val vector) 0 := by
    rw [BoundaryPoint.height_derivative point (mem_chart_source (EuclideanHalfSpace 3) point.val)
      vector] at hinward
    exact hinward
  rw [range_modelWithCornersEuclideanHalfSpace]
  change 0 ≤ (extChartAt (𝓡∂ 3) point.val point.val) 0 + parameter *
    (mvfderiv (I := 𝓡∂ 3) (extChartAt (𝓡∂ 3) point.val) point.val vector) 0
  change extChartAt (𝓡∂ 3) point.val point.val 0 = 0 at hzero
  rw [hzero, zero_add]
  exact mul_nonneg hparameter hdirection

theorem boundary_chartRay_comp_hasDerivWithinAt (point : BoundaryPoint M)
    (vector : SpatialTangent point.val)
    (hinward : 0 ≤ mvfderiv (I := 𝓡∂ 3) (BoundaryPoint.height point) point.val vector)
    {function : M → ℝ}
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point.val) :
    HasDerivWithinAt (function ∘ chartRay point.val vector)
      (mvfderiv (I := 𝓡∂ 3) function point.val vector) (Ici (0 : ℝ)) 0 := by
  let chart := extChartAt (𝓡∂ 3) point.val
  let coordinate := chart point.val
  let direction := mvfderiv (I := 𝓡∂ 3) chart point.val vector
  let tangentDirection := mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart point.val vector
  have hsource := mem_extChartAt_source (I := 𝓡∂ 3) point.val
  have htarget := chart.map_source hsource
  have hinversePoint : chart.symm coordinate = point.val := chart.left_inv hsource
  have hinner := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ 3) htarget
  have houter : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (chart.symm coordinate) := by
    rwa [hinversePoint]
  have hcomposition : DifferentiableWithinAt ℝ (function ∘ chart.symm)
      (range (𝓡∂ 3)) coordinate :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.mp
      (houter.comp_mdifferentiableWithinAt coordinate hinner)
  have hunique : UniqueMDiffWithinAt 𝓘(ℝ, SpatialPoint) (range (𝓡∂ 3)) coordinate := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact (𝓡∂ 3).uniqueDiffOn coordinate (extChartAt_target_subset_range point.val htarget)
  have hchain := congrArg (fun derivative => derivative tangentDirection)
    (mvfderiv_comp_mfderivWithin coordinate houter hinner hunique)
  rw [mvfderivWithin_eq_fderivWithin] at hchain
  have hinverseVector : (mfderivWithin 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) chart.symm
      (range (𝓡∂ 3)) coordinate) tangentDirection = vector :=
    congrArg (fun derivative => derivative vector)
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡∂ 3) hsource)
  have hvalue : fderivWithin ℝ (function ∘ chart.symm) (range (𝓡∂ 3)) coordinate direction =
      mvfderiv (I := 𝓡∂ 3) function point.val vector := by
    change fderivWithin ℝ (function ∘ chart.symm) (range (𝓡∂ 3)) coordinate direction =
      mvfderiv (I := 𝓡∂ 3) function (chart.symm coordinate)
        ((mfderivWithin 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) chart.symm
          (range (𝓡∂ 3)) coordinate) tangentDirection) at hchain
    rwa [hinverseVector, hinversePoint] at hchain
  have hline : HasDerivAt (fun parameter : ℝ => coordinate + parameter • direction) direction 0 := by
    simpa +instances only [one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).smul_const direction).const_add coordinate
  have hmaps : MapsTo (fun parameter : ℝ => coordinate + parameter • direction)
      (Ici 0) (range (𝓡∂ 3)) :=
    fun _ hparameter => boundary_chart_line_mem_range point vector hinward hparameter
  have hresult := hcomposition.hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq
    (0 : ℝ) hline.hasDerivWithinAt hmaps (by simp)
  rw [hvalue] at hresult
  exact hresult

theorem boundary_chartRay_eventually_interior (point : BoundaryPoint M)
    (vector : SpatialTangent point.val)
    (hinward : 0 < mvfderiv (I := 𝓡∂ 3) (BoundaryPoint.height point) point.val vector) :
    ∀ᶠ parameter in 𝓝[>] (0 : ℝ),
      (𝓡∂ 3).IsInteriorPoint (chartRay point.val vector parameter) := by
  let chart := extChartAt (𝓡∂ 3) point.val
  let coordinate := chart point.val
  let direction := mvfderiv (I := 𝓡∂ 3) chart point.val vector
  let line := fun parameter : ℝ => coordinate + parameter • direction
  have hline : Tendsto line (𝓝[>] (0 : ℝ)) (𝓝 coordinate) := by
    have hcontinuous : ContinuousAt line 0 := by fun_prop
    have hlimit : Tendsto line (𝓝[>] (0 : ℝ)) (𝓝 (line 0)) :=
      hcontinuous.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [line, zero_smul, add_zero] using hlimit
  have hwithin : Tendsto line (𝓝[>] (0 : ℝ)) (𝓝[range (𝓡∂ 3)] coordinate) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hline, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with parameter hparameter
    exact boundary_chart_line_mem_range point vector hinward.le hparameter.le
  have hnear := hwithin.eventually (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 3) point.val)
  have hzero := BoundaryPoint.height_on_boundary point point
    (mem_chart_source (EuclideanHalfSpace 3) point.val)
  have hdirection : 0 < direction 0 := by
    rw [BoundaryPoint.height_derivative point (mem_chart_source (EuclideanHalfSpace 3) point.val)
      vector] at hinward
    exact hinward
  change coordinate 0 = 0 at hzero
  filter_upwards [hnear, self_mem_nhdsWithin] with parameter htarget hparameter
  have hsource := chart.map_target htarget
  apply (chart_interior_iff point.val (chart.symm (line parameter)) (by
    simpa only [chart, extChartAt_source] using hsource)).mpr
  change chart (chart.symm (line parameter)) ∈ interior (range (𝓡∂ 3))
  rw [chart.right_inv htarget, interior_range_modelWithCornersEuclideanHalfSpace]
  change 0 < coordinate 0 + parameter * direction 0
  rw [hzero, zero_add]
  exact mul_pos hparameter hdirection

namespace SmoothInitialData

theorem boundaryUnitNormal_ray_derivative (data : SmoothInitialData M) (point : BoundaryPoint M)
    {function : M → ℝ}
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point.val) :
    HasDerivWithinAt (function ∘ chartRay point.val (data.boundaryUnitNormal.value point))
      (mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point)) (Ici (0 : ℝ)) 0 :=
  boundary_chartRay_comp_hasDerivWithinAt point (data.boundaryUnitNormal.value point)
    (data.boundaryUnitNormal_height_pos point point
      (mem_chart_source (EuclideanHalfSpace 3) point.val)).le hfunction

theorem boundaryUnitNormal_enters_end_component [ConnectedSpace M] (data : SmoothInitialData M)
    (endChart : AsymptoticEnd M) (point : BoundaryPoint M) (coordinate : SpatialPoint)
    (hcoordinate : coordinate ∈ endChart.chart.target) :
    ∀ᶠ parameter in 𝓝[>] (0 : ℝ), JoinedIn ((𝓡∂ 3).interior M)
      (chartRay point.val (data.boundaryUnitNormal.value point) parameter)
      (endChart.chart.symm coordinate) := by
  filter_upwards [boundary_chartRay_eventually_interior point (data.boundaryUnitNormal.value point)
    (data.boundaryUnitNormal_height_pos point point
      (mem_chart_source (EuclideanHalfSpace 3) point.val))] with parameter hparameter
  exact endChart.joinedIn_interior_to_end _ hparameter coordinate hcoordinate

end SmoothInitialData

end

end JSPPenrose
