import JSPPenrose.NormalCollarChart

/-!
The actual normal collar has a normalized first metric row at its zero
slice. The proof uses the prescribed unit normal velocity and the
derivative of the actual collar time coordinate.
-/

set_option maxHeartbeats 780000
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NormalCollarChart

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

omit [T2Space M] in
theorem coordinateVector_zero
    (normal : surface.UnitNormalField data)
    (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hinverse : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (hzero : ∀ point, collar (0, point) = surface.map point)
    (hvelocity : ∀ point, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun parameter => collar (parameter, point)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (normal.value point)))
    (center point : S) (hpoint : point ∈ (chartAt SurfacePoint center).source)
    (hsource : ((0 : ℝ), point) ∈ collar.source) :
    (chart collar hforward hinverse center).coordinateVector 0 (surface.map point) =
      normal.value point := by
  let localChart := chart collar hforward hinverse center
  let coordinate := CollarCoordinates.leafInclusion 0 (chartAt SurfacePoint center point)
  obtain ⟨hchartSource, hchartValue⟩ := chart_at_zero collar hforward hinverse center point hpoint hsource
  rw [hzero] at hchartSource hchartValue
  change localChart.chart (surface.map point) = coordinate at hchartValue
  have htarget : coordinate ∈ localChart.chart.target := by
    rw [← hchartValue]
    exact localChart.chart.map_source hchartSource
  have hinverseValue : localChart.chart.symm coordinate = surface.map point := by
    rw [← hchartValue, localChart.chart.left_inv hchartSource]
  let coordinateCurve : ℝ → SpatialPoint := fun parameter =>
    CollarCoordinates.leafInclusion parameter (chartAt SurfacePoint center point)
  have hcoordinateCurve : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, SpatialPoint)
      coordinateCurve 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (spatialDirection 0)) := by
    apply HasFDerivAt.hasMFDerivAt
    simpa only [coordinateCurve, CollarCoordinates.leafInclusion] using!
      ((hasFDerivAt_id (0 : ℝ)).smul_const (spatialDirection 0)).const_add
        (BoundaryModel.inclusion (chartAt SurfacePoint center point))
  have hcomposed :=
    (localChart.chart_differentiable.mdifferentiableAt_symm htarget).hasMFDerivAt.comp 0 hcoordinateCurve
  have hnear : ∀ᶠ parameter : ℝ in 𝓝 0, (parameter, point) ∈ collar.source :=
    ((continuous_id.prodMk continuous_const).continuousAt.tendsto)
      (collar.open_source.mem_nhds hsource)
  have hagreement : (localChart.chart.symm ∘ coordinateCurve) =ᶠ[𝓝 0]
      (fun parameter => collar (parameter, point)) := by
    filter_upwards [hnear] with parameter hparameter
    have hproduct : (parameter, point) ∈ (productChart center).source := by
      rw [productChart_source]
      exact ⟨mem_univ _, hpoint⟩
    change collar ((productChart center).symm (coordinateCurve parameter)) = _
    rw [show coordinateCurve parameter = productChart center (parameter, point) from
      (productChart_apply center point parameter).symm,
      (productChart center).left_inv hproduct]
  have hactual := (hvelocity point).congr_of_eventuallyEq_abuse hagreement
  have hequal := hasMFDerivAt_unique hcomposed hactual
  have hvector := congrArg (fun derivative : ℝ →L[ℝ] SpatialTangent (surface.map point) =>
    derivative 1) hequal
  rw [← hinverseValue] at hvector ⊢
  rw [localChart.coordinateVector_in_chart 0 htarget]
  change mfderiv 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) localChart.chart.symm coordinate
      ((1:ℝ) • spatialDirection 0) = (1:ℝ) • normal.value point at hvector
  simpa only [one_smul] using! hvector

omit [T2Space M] in
theorem metric_normal_row
    (normal : surface.UnitNormalField data)
    (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hinverse : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (hzero : ∀ point, collar (0, point) = surface.map point)
    (hvelocity : ∀ point, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun parameter => collar (parameter, point)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (normal.value point)))
    (center point : S) (hpoint : point ∈ (chartAt SurfacePoint center).source)
    (hsource : ((0 : ℝ), point) ∈ collar.source) (index : SpatialIndex) :
    (chart collar hforward hinverse center).metricInCoordinates data
      (CollarCoordinates.leafInclusion 0 (chartAt SurfacePoint center point)) 0 index =
        if index = 0 then 1 else 0 := by
  let localChart := chart collar hforward hinverse center
  let coordinate := CollarCoordinates.leafInclusion 0 (chartAt SurfacePoint center point)
  obtain ⟨hchartSource, hchartValue⟩ := chart_at_zero collar hforward hinverse center point hpoint hsource
  rw [hzero] at hchartSource hchartValue
  change localChart.chart (surface.map point) = coordinate at hchartValue
  have htarget : coordinate ∈ localChart.chart.target := by
    rw [← hchartValue]
    exact localChart.chart.map_source hchartSource
  have hinverseValue : localChart.chart.symm coordinate = surface.map point := by
    rw [← hchartValue, localChart.chart.left_inv hchartSource]
  have hnormal := coordinateVector_zero normal collar hforward hinverse hzero hvelocity
    center point hpoint hsource
  have hgradient := (normal.collarTime_gradient_at_zero collar (fun _ => 1) hzero hforward hinverse
    (by simpa only [one_smul] using hvelocity) point hsource zero_lt_one).2.2.1
  simp only [inv_one, one_smul] at hgradient
  have htimeSmooth :=
    (EmbeddedSurface.UnitNormalField.collarTime_smooth collar hinverse
      (surface.map point) (by rw [← hzero point]; exact collar.map_source hsource)).contMDiffAt
      (collar.open_target.mem_nhds (by rw [← hzero point]; exact collar.map_source hsource))
  have htimeDerivative := localChart.coordinateVector_derivative_of_eq index htarget
    (by rw [hinverseValue]; exact htimeSmooth.mdifferentiableAt (by simp))
    (fun other hother => chart_time collar hforward hinverse center hother)
  change data.metric.inner (localChart.chart.symm coordinate)
    (localChart.inverseDifferential coordinate (spatialDirection 0))
    (localChart.inverseDifferential coordinate (spatialDirection index)) = _
  rw [← localChart.coordinateVector_in_chart 0 htarget,
    ← localChart.coordinateVector_in_chart index htarget, hinverseValue, hnormal,
    ← hgradient, data.gradient_pairing]
  rw [hinverseValue] at htimeDerivative
  rw [htimeDerivative]
  unfold partialDerivative
  change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)) coordinate (spatialDirection index) = _
  rw [(EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).fderiv]
  simp [spatialDirection, eq_comm]

omit [T2Space M] in
theorem metric_normal_row_germ
    (normal : surface.UnitNormalField data)
    (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hinverse : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (hzero : ∀ point, collar (0, point) = surface.map point)
    (hvelocity : ∀ point, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun parameter => collar (parameter, point)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (normal.value point)))
    (center point : S) (hpoint : point ∈ (chartAt SurfacePoint center).source)
    (hsource : ∀ other, ((0 : ℝ), other) ∈ collar.source) (index : SpatialIndex) :
    (fun other : SurfacePoint => (chart collar hforward hinverse center).metricInCoordinates data
      (CollarCoordinates.leafInclusion 0 other) 0 index) =ᶠ[𝓝 (chartAt SurfacePoint center point)]
        (fun _ => if index = 0 then (1 : ℝ) else 0) := by
  let surfaceChart := chartAt SurfacePoint center
  have htarget : surfaceChart point ∈ surfaceChart.target := surfaceChart.map_source hpoint
  filter_upwards [surfaceChart.open_target.mem_nhds htarget] with coordinate hcoordinate
  have hrow := metric_normal_row normal collar hforward hinverse hzero hvelocity center
    (surfaceChart.symm coordinate) (surfaceChart.map_target hcoordinate)
    (hsource (surfaceChart.symm coordinate)) index
  rwa [surfaceChart.right_inv hcoordinate] at hrow

end

end JSPPenrose.NormalCollarChart
