import JSPPenrose.NormalCollarInverse
import JSPPenrose.NormalCollarCompactCoordinates
import JSPPenrose.LocalConstraintDensities

/-!
An ambient transplant agreeing with the inverse-collar pullback has the
same constraint densities as the incoming compact collar on that region.
The comparison uses the actual two inverse charts and their differentials.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 100000

namespace JSPPenrose.NormalCollarData

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {left right : ℝ} [hinterval : Fact (left < right)]

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S] in
theorem compactInverse_compactMap
    (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hcontained : ∀ point : S × Icc left right, timeFirstInclusion point ∈ collar.source)
    (point : S × Icc left right) :
    compactInverse (left := left) (right := right) collar (compactMap collar point) = point := by
  change ((collar.symm (collar (timeFirstInclusion point))).2,
    projIcc left right hinterval.out.le (collar.symm (collar (timeFirstInclusion point))).1) = point
  rw [collar.left_inv (hcontained point)]
  apply Prod.ext
  · rfl
  · exact projIcc_val hinterval.out.le point.2

omit [T2Space M] in
theorem compactInverse_inverse_chart
    (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hbackward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (hcontained : ∀ point : S × Icc left right, timeFirstInclusion point ∈ collar.source)
    (center : S) (coordinate : SpatialPoint)
    (hleft : left < coordinate 0) (hright : coordinate 0 < right) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    compactInverse (left := left) (right := right) collar ((NormalCollarChart.chart collar hforward hbackward center).chart.symm coordinate) =
      (ProductCollar.interiorChart center).chart.symm coordinate := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  rw [← compactMap_inverse_chart collar hforward hbackward center coordinate hleft hright]
  exact compactInverse_compactMap collar hcontained _

omit [T2Space M] in
theorem transplanted_constraint_densities [CompactSpace S]
    (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hbackward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (hcontained : ∀ point : S × Icc left right, timeFirstInclusion point ∈ collar.source) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    ∀ (incoming : SmoothInitialData (S × Icc left right)) (result : SmoothInitialData M)
      (region : Set M), IsOpen region → region ⊆ inverseStrip (left := left) (right := right) collar →
      (∀ point ∈ region,
        result.metric.inner point = SmoothMetricPullback.form incoming.metric (compactInverse (left := left) (right := right) collar) point ∧
        result.secondFundamentalForm point =
          SmoothMetricPullback.tensor incoming.secondFundamentalForm (compactInverse (left := left) (right := right) collar) point) →
      ∀ point ∈ region,
        result.intrinsicEnergyDensity point = incoming.intrinsicEnergyDensity (compactInverse (left := left) (right := right) collar point) ∧
        result.intrinsicMomentumNormSq point = incoming.intrinsicMomentumNormSq (compactInverse (left := left) (right := right) collar point) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  intro incoming result region hopen hsubset hagrees point hpoint
  have hstrip := hsubset hpoint
  let pair := compactInverse (left := left) (right := right) collar point
  let center := pair.1
  let source := NormalCollarChart.chart collar hforward hbackward center
  let target := ProductCollar.interiorChart (left := left) (right := right) center
  let coordinate := source.chart point
  have hinverseTime : pair.2.val = (collar.symm point).1 := by
    change ((projIcc left right hinterval.out.le (collar.symm point).1 : Icc left right) : ℝ) = _
    rw [projIcc_of_mem hinterval.out.le ⟨hstrip.2.1.le, hstrip.2.2.le⟩]
  have hsource : point ∈ source.chart.source := by
    change point ∈ collar.target ∩ collar.symm ⁻¹' (NormalCollarChart.productChart center).source
    refine ⟨hstrip.1, ?_⟩
    rw [NormalCollarChart.productChart_source]
    exact ⟨mem_univ _, mem_chart_source SurfacePoint center⟩
  have hsourceTarget : coordinate ∈ source.chart.target := source.chart.map_source hsource
  have hcoordinateTime : coordinate 0 = pair.2.val := by
    change (NormalCollarChart.productChart center
      ((collar.symm point).1, (collar.symm point).2)) 0 = pair.2.val
    rw [NormalCollarChart.productChart_apply]
    simpa only [CollarCoordinates.leafInclusion_zero] using hinverseTime.symm
  have hleft : left < coordinate 0 := by
    rw [hcoordinateTime, hinverseTime]
    exact hstrip.2.1
  have hright : coordinate 0 < right := by
    rw [hcoordinateTime, hinverseTime]
    exact hstrip.2.2
  have htarget : coordinate ∈ target.chart.target := by
    rw [ProductCollar.interiorChart_target]
    refine ⟨?_, hleft, hright⟩
    change BoundaryModel.projection (NormalCollarChart.productChart center
      ((collar.symm point).1, (collar.symm point).2)) ∈ _
    rw [NormalCollarChart.productChart_apply]
    have hproj (a : ℝ) (v : SurfacePoint) :
        BoundaryModel.projection (CollarCoordinates.leafInclusion a v) = v := by
      ext j
      exact CollarCoordinates.leafInclusion_succ a v j
    rw [hproj]
    exact (chartAt SurfacePoint center).map_source (mem_chart_source SurfacePoint center)
  have hnear : ∀ᶠ other in 𝓝 coordinate,
      source.chart.symm other ∈ region ∧ other ∈ source.chart.target ∧ other ∈ target.chart.target := by
    have hregion : ∀ᶠ other in 𝓝 coordinate, source.chart.symm other ∈ region :=
      source.chart.continuousAt_symm hsourceTarget (by
        rw [source.chart.left_inv hsource]
        exact hopen.mem_nhds hpoint)
    filter_upwards [hregion, source.chart.open_target.mem_nhds hsourceTarget,
      target.chart.open_target.mem_nhds htarget] with other hregion hsource htarget
    exact ⟨hregion, hsource, htarget⟩
  have hfields : (source.metricInCoordinates result =ᶠ[𝓝 coordinate] target.metricInCoordinates incoming) ∧
      (source.tensorInCoordinates result =ᶠ[𝓝 coordinate] target.tensorInCoordinates incoming) := by
    have hboth : ∀ᶠ other in 𝓝 coordinate,
        source.metricInCoordinates result other = target.metricInCoordinates incoming other ∧
        source.tensorInCoordinates result other = target.tensorInCoordinates incoming other := by
      filter_upwards [hnear] with other hother
      have hpointStrip := hsubset hother.1
      have hmapAt := (compactInverse_smoothOn (left := left) (right := right) collar hbackward _ hpointStrip).contMDiffAt
        ((inverseStrip_isOpen (left := left) (right := right) collar).mem_nhds hpointStrip)
      have halign : (compactInverse (left := left) (right := right) collar ∘ source.chart.symm) =ᶠ[𝓝 other] target.chart.symm := by
        filter_upwards [target.chart.open_target.mem_nhds hother.2.2] with value hvalue
        rw [ProductCollar.interiorChart_target] at hvalue
        exact compactInverse_inverse_chart (left := left) (right := right) collar hforward hbackward hcontained center value
          hvalue.2.1 hvalue.2.2
      have hchain := mfderiv_comp other (hmapAt.mdifferentiableAt (by simp))
        (source.chart_differentiable.mdifferentiableAt_symm hother.2.1)
      have halignDerivative : mfderiv 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) (compactInverse (left := left) (right := right) collar ∘ source.chart.symm) other =
        mfderiv 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) target.chart.symm other := halign.mfderiv_eq
      rw [hchain] at halignDerivative
      have hvalue := halign.self_of_nhds
      dsimp only [Function.comp_apply] at hvalue
      have hvector (index : SpatialIndex) :
          mfderiv (𝓡∂ 3) (𝓡∂ 3) (compactInverse (left := left) (right := right) collar) (source.chart.symm other)
            (source.inverseDifferential other (spatialDirection index)) =
          target.inverseDifferential other (spatialDirection index) :=
        congrArg (fun linear => linear (spatialDirection index)) halignDerivative
      have hactual := hagrees _ hother.1
      constructor
      · ext row column
        change result.metric.inner (source.chart.symm other)
          (source.inverseDifferential other (spatialDirection row))
          (source.inverseDifferential other (spatialDirection column)) = _
        rw [hactual.1]
        change incoming.metric.inner (compactInverse (left := left) (right := right) collar (source.chart.symm other))
          (mfderiv (𝓡∂ 3) (𝓡∂ 3) (compactInverse (left := left) (right := right) collar) (source.chart.symm other)
            (source.inverseDifferential other (spatialDirection row)))
          (mfderiv (𝓡∂ 3) (𝓡∂ 3) (compactInverse (left := left) (right := right) collar) (source.chart.symm other)
            (source.inverseDifferential other (spatialDirection column))) = _
        simp only [hvector, SmoothCoordinateChart.metricInCoordinates]
        exact congrArg (fun u => incoming.metric.inner u
          (target.inverseDifferential other (spatialDirection row))
          (target.inverseDifferential other (spatialDirection column))) hvalue
      · ext row column
        change result.secondFundamentalForm (source.chart.symm other)
          (source.inverseDifferential other (spatialDirection row))
          (source.inverseDifferential other (spatialDirection column)) = _
        rw [hactual.2]
        change incoming.secondFundamentalForm (compactInverse (left := left) (right := right) collar (source.chart.symm other))
          (mfderiv (𝓡∂ 3) (𝓡∂ 3) (compactInverse (left := left) (right := right) collar) (source.chart.symm other)
            (source.inverseDifferential other (spatialDirection row)))
          (mfderiv (𝓡∂ 3) (𝓡∂ 3) (compactInverse (left := left) (right := right) collar) (source.chart.symm other)
            (source.inverseDifferential other (spatialDirection column))) = _
        simp only [hvector, SmoothCoordinateChart.tensorInCoordinates]
        exact congrArg (fun u => incoming.secondFundamentalForm u
          (target.inverseDifferential other (spatialDirection row))
          (target.inverseDifferential other (spatialDirection column))) hvalue
    exact ⟨hboth.mono (fun _ h => h.1), hboth.mono (fun _ h => h.2)⟩
  have hfirst := source.constraint_densities_of_germs result hsourceTarget hfields.1 hfields.2
  have hsecond := target.constraint_densities_of_germs incoming htarget
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
  rw [source.chart.left_inv hsource] at hfirst
  have hpointValue : target.chart.symm coordinate = pair := by
    rw [← compactInverse_inverse_chart (left := left) (right := right) collar hforward hbackward hcontained center coordinate hleft hright,
      source.chart.left_inv hsource]
  rw [hpointValue] at hsecond
  exact ⟨hfirst.2.1.trans hsecond.2.1.symm, hfirst.2.2.2.1.trans hsecond.2.2.2.1.symm⟩


end

end JSPPenrose.NormalCollarData
