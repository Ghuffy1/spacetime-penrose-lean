import JSPPenrose.CommonCollarConstraintMargin
import JSPPenrose.CommonCollarFiniteCover
import JSPPenrose.FullMetricFiniteActualData

/-!
The actual common collar has one smooth intrinsic interpolation with
strict DEC throughout a closed neighborhood of its initial leaf. Compact
constraint margins and finite coordinate profiles are constructed here.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 690000

namespace JSPPenrose.NormalCollarData

noncomputable section

open Bundle Filter Manifold Metric Set
open scoped BigOperators ContDiff Manifold Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [Nonempty S]
  {left right : ℝ} [Fact (left < right)]

theorem exists_common_collar_local_smoothing (hleft : left < 0) (hright : 0 < right) (supply : ℝ) (hs : 0 < supply)
    {cap : ℝ} (hcap : 0 < cap) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    ∀ first second : SmoothInitialData (S × Icc left right),
      (∀ point : S, supply ≤ first.intrinsicEnergyDensity (point, ⟨0, hleft.le, hright.le⟩) -
        Real.sqrt (first.intrinsicMomentumNormSq (point, ⟨0, hleft.le, hright.le⟩))) →
      (∀ point : S, supply ≤ second.intrinsicEnergyDensity (point, ⟨0, hleft.le, hright.le⟩) -
        Real.sqrt (second.intrinsicMomentumNormSq (point, ⟨0, hleft.le, hright.le⟩))) →
      (∀ center coordinate, coordinate ∈ (chartAt SurfacePoint center).target →
        (ProductCollar.interiorChart center).metricInCoordinates second (CollarCoordinates.leafInclusion 0 coordinate) =
          (ProductCollar.interiorChart center).metricInCoordinates first (CollarCoordinates.leafInclusion 0 coordinate)) →
      (∀ center coordinate, coordinate ∈ (chartAt SurfacePoint center).target → ∀ index,
        (ProductCollar.interiorChart center).metricInCoordinates first
          (CollarCoordinates.leafInclusion 0 coordinate) 0 index = if index = 0 then 1 else 0) →
      (∀ center coordinate, coordinate ∈ (chartAt SurfacePoint center).target → ∀ index,
        (ProductCollar.interiorChart center).tensorComponents first.traceReversedData.secondFundamentalForm
          (CollarCoordinates.leafInclusion 0 coordinate) 0 index =
        (ProductCollar.interiorChart center).tensorComponents second.traceReversedData.secondFundamentalForm
          (CollarCoordinates.leafInclusion 0 coordinate) 0 index) →
      (∀ center coordinate, coordinate ∈ (chartAt SurfacePoint center).target →
        0 < CollarCoordinates.fullNormalTrace
          ((ProductCollar.interiorChart center).metricInCoordinates first (CollarCoordinates.leafInclusion 0 coordinate))
          (tensorPartialDerivative 0 ((ProductCollar.interiorChart center).metricInCoordinates second)
              (CollarCoordinates.leafInclusion 0 coordinate) -
            tensorPartialDerivative 0 ((ProductCollar.interiorChart center).metricInCoordinates first)
              (CollarCoordinates.leafInclusion 0 coordinate))) →
      ∃ radius transitionLeft transitionRight threshold : ℝ,
        0 < radius ∧ left < -radius ∧ radius < right ∧ radius < cap ∧
        1 / 2 < transitionLeft ∧ transitionLeft < transitionRight ∧ transitionRight < 1 ∧ 0 < threshold ∧
        ∀ scale, threshold ≤ scale → ∀ point : S × Icc left right,
          compactTime point ∈ Icc (-radius) radius →
            let actual := first.fullExactSmoothedData second compactTime compactTime_smooth
              (radius / 3) (2 * radius / 3) transitionLeft transitionRight scale
            (supply / 2) / 4 < actual.intrinsicEnergyDensity point - Real.sqrt (actual.intrinsicMomentumNormSq point) := by
  classical
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  intro first second hfirst hsecond hseamMetric hseamRow hseamMomentum htrace
  obtain ⟨R, hR, hleftR, hrightR, hgood⟩ :=
    exists_common_constraint_margin hleft hright supply hs first second hfirst hsecond
  let radius := min R (cap / 2)
  have hradius : 0 < radius := lt_min hR (half_pos hcap)
  have hR' : radius ≤ R := min_le_left _ _
  have hc : radius < cap := (min_le_right _ _).trans_lt (half_lt_self hcap)
  have hleftRadius : left < -radius := hleftR.trans_le (neg_le_neg hR')
  have hrightRadius : radius < right := hR'.trans_lt hrightR
  have hmargins := fun p hp => hgood p (le_trans hp hR')
  let margin := supply / 2
  have hmargin : 0 < margin := half_pos hs
  obtain ⟨centers, hcenters, radii, hradii, htargets, hcoverage⟩ :=
    exists_finite_common_collar_charts (S := S) radius radius hradius.le hradius hleftRadius hrightRadius
  let index := {center : S // center ∈ centers}
  obtain ⟨one, hone⟩ := hcenters
  let : Nonempty index := ⟨⟨one, hone⟩⟩
  let charts : index → SmoothCoordinateChart (S × Icc left right) :=
    fun center => ProductCollar.interiorChart center.val
  let points : index → Set SurfacePoint :=
    fun center => closedBall (chartAt SurfacePoint center.val center.val) (radii center.val)
  let region : Set (S × Icc left right) := {point | compactTime point ∈ Icc (-radius) radius}
  have hpointTime (i : index) (coordinate : SpatialPoint) (htarget : coordinate ∈ (charts i).chart.target) :
      compactTime ((charts i).chart.symm coordinate) = coordinate 0 := by
    rw [ProductCollar.interiorChart_target] at htarget
    exact compact_coordinate_time i.val coordinate htarget.2.1 htarget.2.2
  have hfirstMargin (i : index) (currentTime : ℝ) (htime : currentTime ∈ Icc (0 : ℝ) radius)
      (coordinate : SurfacePoint) (hcoordinate : coordinate ∈ points i) :
      margin ≤ first.intrinsicEnergyDensity ((charts i).chart.symm (CollarCoordinates.leafInclusion currentTime coordinate)) -
        Real.sqrt (first.intrinsicMomentumNormSq
          ((charts i).chart.symm (CollarCoordinates.leafInclusion currentTime coordinate))) := by
    have htimeFull : currentTime ∈ Icc (-radius) radius := ⟨(neg_nonpos.mpr hradius.le).trans htime.1, htime.2⟩
    have htarget := htargets i.val i.property ⟨(currentTime,coordinate), ⟨htimeFull, hcoordinate⟩,rfl⟩
    have hvalue := hpointTime i _ htarget
    have habs : |compactTime ((charts i).chart.symm (CollarCoordinates.leafInclusion currentTime coordinate))| ≤ radius := by
      rw [hvalue, CollarCoordinates.leafInclusion_zero, abs_of_nonneg htime.1]
      exact htime.2
    exact (hmargins _ habs).1
  have hsecondMargin (i : index) (currentTime : ℝ) (htime : currentTime ∈ Icc (-radius) 0)
      (coordinate : SurfacePoint) (hcoordinate : coordinate ∈ points i) :
      margin ≤ second.intrinsicEnergyDensity ((charts i).chart.symm (CollarCoordinates.leafInclusion currentTime coordinate)) -
        Real.sqrt (second.intrinsicMomentumNormSq
          ((charts i).chart.symm (CollarCoordinates.leafInclusion currentTime coordinate))) := by
    have htimeFull : currentTime ∈ Icc (-radius) radius := ⟨htime.1, htime.2.trans hradius.le⟩
    have htarget := htargets i.val i.property ⟨(currentTime,coordinate), ⟨htimeFull, hcoordinate⟩,rfl⟩
    have hvalue := hpointTime i _ htarget
    have habs : |compactTime ((charts i).chart.symm (CollarCoordinates.leafInclusion currentTime coordinate))| ≤ radius := by
      rw [hvalue, CollarCoordinates.leafInclusion_zero]
      exact abs_le.mpr ⟨htime.1, htime.2.trans hradius.le⟩
    exact (hmargins _ habs).2
  obtain ⟨transitionLeft, transitionRight, threshold, htransitionLeft, horder, htransitionRight, hthreshold, hstrict⟩ :=
    first.exists_full_finite_actual_strictDEC second compactTime compactTime_smooth charts region points
      (fun i => isCompact_closedBall _ _) radius radius hradius.le hradius
      (fun i => htargets i.val i.property)
      (fun i coordinate hcoordinate => hseamMetric i.val coordinate (by
        rw [ProductCollar.interiorChart_target] at hcoordinate
        simpa only [CollarCoordinates.leafInclusion, map_add, map_smul, zero_smul,
          map_zero, add_zero, zero_add, BoundaryModel.projection_inclusion] using hcoordinate.1))
      (fun i coordinate hcoordinate => hseamRow i.val coordinate (by
        rw [ProductCollar.interiorChart_target] at hcoordinate
        simpa only [CollarCoordinates.leafInclusion, map_add, map_smul, zero_smul,
          map_zero, add_zero, zero_add, BoundaryModel.projection_inclusion] using hcoordinate.1))
      (fun i coordinate hcoordinate => hseamMomentum i.val coordinate (by
        rw [ProductCollar.interiorChart_target] at hcoordinate
        simpa only [CollarCoordinates.leafInclusion, map_add, map_smul, zero_smul,
          map_zero, add_zero, zero_add, BoundaryModel.projection_inclusion] using hcoordinate.1))
      (fun i coordinate hcoordinate => htrace i.val coordinate ((hradii i.val).2 hcoordinate))
      margin hmargin hfirstMargin hsecondMargin hpointTime (by
        intro point hpoint
        obtain ⟨center, hcenter, hsource, hcoordinate⟩ := hcoverage point hpoint
        exact ⟨⟨center, hcenter⟩, hsource, hpoint, hcoordinate⟩)
  exact ⟨radius, transitionLeft, transitionRight, threshold, hradius, hleftRadius, hrightRadius, hc,
    htransitionLeft, horder, htransitionRight, hthreshold, hstrict⟩

end

end JSPPenrose.NormalCollarData
