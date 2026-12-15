import JSPPenrose.FullMetricFiniteLocalProfiles
import JSPPenrose.FullMetricExactIntrinsicGerms
import JSPPenrose.LocalCoordinateTensorRegularity
import JSPPenrose.CommonCollarSeamMomentum

/-!
The finite local profiles are constructed from two actual initial-data
sets. The resulting common scale proves strict DEC for the same intrinsic
interpolation on the covered region.
-/

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1950000

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

private theorem patch_bound (g K : TensorField) (pts : Set SurfacePoint) (r s m : ℝ)
    {P : Prop}
    (h : (∀ t ∈ Icc (-r) s, ∀ z ∈ pts,
      (g (CollarCoordinates.leafInclusion t z)).PosDef ∧
      m / 4 < energyDensity g K (CollarCoordinates.leafInclusion t z) -
        Real.sqrt (momentumNormSq g K (CollarCoordinates.leafInclusion t z))) ∧ P)
    {t : ℝ} {z : SurfacePoint} {x : SpatialPoint}
    (ht : t ∈ Icc (-r) s) (hz : z ∈ pts) (hx : CollarCoordinates.leafInclusion t z = x) :
    m / 4 < energyDensity g K x - Real.sqrt (momentumNormSq g K x) := by
  subst x
  exact (h.1 t ht z hz).2

theorem exists_full_finite_actual_strictDEC
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (first second : SmoothInitialData M) (time : M → ℝ)
    (htime : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ time)
    (charts : ι → SmoothCoordinateChart M) (region : Set M)
    (points : ι → Set SurfacePoint) (hpoints : ∀ i, IsCompact (points i))
    (past future : ℝ) (hpast : 0 ≤ past) (hfuture : 0 < future)
    (hregionTarget : ∀ i, (fun pair : ℝ × SurfacePoint => CollarCoordinates.leafInclusion pair.1 pair.2) ''
      (Icc (-past) future ×ˢ points i) ⊆ (charts i).chart.target)
    (hseamMetric : ∀ i point, CollarCoordinates.leafInclusion 0 point ∈ (charts i).chart.target →
      (charts i).metricInCoordinates second (CollarCoordinates.leafInclusion 0 point) =
        (charts i).metricInCoordinates first (CollarCoordinates.leafInclusion 0 point))
    (hseamRow : ∀ i point, CollarCoordinates.leafInclusion 0 point ∈ (charts i).chart.target → ∀ index,
      (charts i).metricInCoordinates first (CollarCoordinates.leafInclusion 0 point) 0 index =
        if index = 0 then 1 else 0)
    (hseamMomentum : ∀ i point, CollarCoordinates.leafInclusion 0 point ∈ (charts i).chart.target → ∀ index,
      (charts i).tensorComponents first.traceReversedData.secondFundamentalForm
          (CollarCoordinates.leafInclusion 0 point) 0 index =
        (charts i).tensorComponents second.traceReversedData.secondFundamentalForm
          (CollarCoordinates.leafInclusion 0 point) 0 index)
    (htrace : ∀ i, ∀ point ∈ points i,
      0 < CollarCoordinates.fullNormalTrace
        ((charts i).metricInCoordinates first (CollarCoordinates.leafInclusion 0 point))
        (tensorPartialDerivative 0 ((charts i).metricInCoordinates second) (CollarCoordinates.leafInclusion 0 point) -
          tensorPartialDerivative 0 ((charts i).metricInCoordinates first) (CollarCoordinates.leafInclusion 0 point)))
    (gap : ℝ) (hgap : 0 < gap)
    (hfirstMargin : ∀ i, ∀ currentTime ∈ Icc (0 : ℝ) future, ∀ point ∈ points i,
      gap ≤ first.intrinsicEnergyDensity ((charts i).chart.symm (CollarCoordinates.leafInclusion currentTime point)) -
        Real.sqrt (first.intrinsicMomentumNormSq
          ((charts i).chart.symm (CollarCoordinates.leafInclusion currentTime point))))
    (hsecondMargin : ∀ i, ∀ currentTime ∈ Icc (-past) 0, ∀ point ∈ points i,
      gap ≤ second.intrinsicEnergyDensity ((charts i).chart.symm (CollarCoordinates.leafInclusion currentTime point)) -
        Real.sqrt (second.intrinsicMomentumNormSq
          ((charts i).chart.symm (CollarCoordinates.leafInclusion currentTime point))))
    (hcoordinateTime : ∀ i, ∀ coordinate ∈ (charts i).chart.target,
      time ((charts i).chart.symm coordinate) = coordinate 0)
    (hcover : ∀ point ∈ region, ∃ i, point ∈ (charts i).chart.source ∧
      time point ∈ Icc (-past) future ∧ BoundaryModel.projection ((charts i).chart point) ∈ points i) :
    ∃ left right threshold : ℝ, 1 / 2 < left ∧ left < right ∧ right < 1 ∧ 0 < threshold ∧
      ∀ scale, threshold ≤ scale → ∀ point ∈ region,
        let actual := first.fullExactSmoothedData second time htime
          (future / 3) (2 * future / 3) left right scale
        gap / 4 < actual.intrinsicEnergyDensity point - Real.sqrt (actual.intrinsicMomentumNormSq point) := by
  let localReference : ι → TensorField := fun i => (charts i).metricInCoordinates first
  let localJoined : ι → TensorField := fun i => (charts i).metricInCoordinates second
  let localTensor : ι → TensorField := fun i => (charts i).tensorInCoordinates first
  let localJoinedTensor : ι → TensorField := fun i => (charts i).tensorInCoordinates second
  have hseam (i : ι) (point : SurfacePoint)
      (hpoint : CollarCoordinates.leafInclusion 0 point ∈ (charts i).chart.target) (index : SpatialIndex) :
      CollarCoordinates.fullTraceReversedField (localReference i) (localTensor i)
          (CollarCoordinates.leafInclusion 0 point) 0 index =
        CollarCoordinates.fullTraceReversedField (localJoined i) (localJoinedTensor i)
          (CollarCoordinates.leafInclusion 0 point) 0 index := by
    change CollarCoordinates.fullTraceReversedField ((charts i).metricInCoordinates first)
        ((charts i).tensorInCoordinates first) (CollarCoordinates.leafInclusion 0 point) 0 index =
      CollarCoordinates.fullTraceReversedField ((charts i).metricInCoordinates second)
        ((charts i).tensorInCoordinates second) (CollarCoordinates.leafInclusion 0 point) 0 index
    rw [← (charts i).traceReversed_tensorComponents first hpoint,
      ← (charts i).traceReversed_tensorComponents second hpoint]
    exact hseamMomentum i point hpoint index
  have hfirstCoordinateMargin (i : ι) (currentTime : ℝ) (htimePoint : currentTime ∈ Icc (0 : ℝ) future)
      (point : SurfacePoint) (hpoint : point ∈ points i) :
      gap ≤ energyDensity (localReference i) (localTensor i) (CollarCoordinates.leafInclusion currentTime point) -
        Real.sqrt (momentumNormSq (localReference i) (localTensor i) (CollarCoordinates.leafInclusion currentTime point)) := by
    have htarget := hregionTarget i ⟨(currentTime,point),⟨⟨(neg_nonpos.mpr hpast).trans htimePoint.1, htimePoint.2⟩, hpoint⟩,rfl⟩
    have hconstraints := (charts i).constraint_densities_of_germs first htarget
      Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
    have hmargin := hfirstMargin i currentTime htimePoint point hpoint
    rwa [hconstraints.2.1, hconstraints.2.2.2.1] at hmargin
  have hsecondCoordinateMargin (i : ι) (currentTime : ℝ) (htimePoint : currentTime ∈ Icc (-past) 0)
      (point : SurfacePoint) (hpoint : point ∈ points i) :
      gap ≤ energyDensity (localJoined i) (localJoinedTensor i) (CollarCoordinates.leafInclusion currentTime point) -
        Real.sqrt (momentumNormSq (localJoined i) (localJoinedTensor i) (CollarCoordinates.leafInclusion currentTime point)) := by
    have htarget := hregionTarget i ⟨(currentTime,point),⟨⟨htimePoint.1, htimePoint.2.trans hfuture.le⟩, hpoint⟩,rfl⟩
    have hconstraints := (charts i).constraint_densities_of_germs second htarget
      Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
    have hmargin := hsecondMargin i currentTime htimePoint point hpoint
    rwa [hconstraints.2.1, hconstraints.2.2.2.1] at hmargin
  obtain ⟨reference, difference, joined, tensor, tensorDifference, left, right, threshold,
      hequality, hleft, horder, hright, hthreshold, hlocal, hstrict⟩ :=
    CollarCoordinates.exists_full_finite_local_profile_smoothing localReference localJoined localTensor localJoinedTensor
      (fun i => (charts i).chart.target) (fun i => (charts i).chart.open_target)
      (fun i _ h => (charts i).metricInCoordinates_contDiffAt first h)
      (fun i _ h => (charts i).metricInCoordinates_contDiffAt second h)
      (fun i _ h => (charts i).tensorInCoordinates_contDiffAt first h)
      (fun i _ h => (charts i).tensorInCoordinates_contDiffAt second h)
      (fun i _ h => (charts i).metricInCoordinates_posDef first h)
      (fun i _ h => (charts i).metricInCoordinates_posDef second h)
      (fun i _ _ => (charts i).tensorInCoordinates_symmetric first _)
      (fun i _ _ => (charts i).tensorInCoordinates_symmetric second _)
      hseamMetric hseamRow hseam points hpoints past future hpast hfuture hregionTarget
      htrace (fun _ => gap) (fun _ => hgap) hfirstCoordinateMargin hsecondCoordinateMargin
  refine ⟨left, right, threshold, hleft, horder, hright, hthreshold, ?_⟩
  intro scale hscale point hpoint
  obtain ⟨i, hsource, htimePoint, hpointSet⟩ := hcover point hpoint
  let chart := charts i
  let coordinate := chart.chart point
  have htarget : coordinate ∈ chart.chart.target := chart.chart.map_source hsource
  have htimeValue : coordinate 0 = time point := by
    have h := hcoordinateTime i coordinate htarget
    rw [chart.chart.left_inv hsource] at h
    exact h.symm
  have hsplit : CollarCoordinates.leafInclusion (time point) (BoundaryModel.projection coordinate) = coordinate := by
    ext index
    refine Fin.cases ?_ (fun index => ?_) index
    · simpa only [CollarCoordinates.leafInclusion_zero] using htimeValue.symm
    · exact CollarCoordinates.leafInclusion_succ _ _ index
  have hcore : coordinate ∈ (fun pair : ℝ × SurfacePoint => CollarCoordinates.leafInclusion pair.1 pair.2) ''
      (Icc (-past) future ×ˢ points i) := by
    exact ⟨(time point,BoundaryModel.projection coordinate),⟨htimePoint,hpointSet⟩,hsplit⟩
  obtain ⟨hfirst, hsecond, hfirstMomentum, hsecondMomentum⟩ := hlocal i coordinate hcore
  have hfirstActual : chart.tensorComponents first.traceReversedData.secondFundamentalForm =ᶠ[𝓝 coordinate]
      tensor i := by
    filter_upwards [chart.chart.open_target.mem_nhds htarget, hfirstMomentum] with other hother hmomentum
    exact (chart.traceReversed_tensorComponents first hother).trans hmomentum.symm
  have hsecondActual : chart.tensorComponents second.traceReversedData.secondFundamentalForm =ᶠ[𝓝 coordinate]
      (fun other => tensor i other + tensorDifference i other) := by
    filter_upwards [chart.chart.open_target.mem_nhds htarget, hsecondMomentum] with other hother hmomentum
    exact (chart.traceReversed_tensorComponents second hother).trans hmomentum.symm
  have htimeNear : (fun other => time (chart.chart.symm other)) =ᶠ[𝓝 coordinate] (fun other => other 0) := by
    filter_upwards [chart.chart.open_target.mem_nhds htarget] with other hother
    exact hcoordinateTime i other hother
  let leaf := CollarCoordinates.fullSmoothedMetric (reference i)
    (CollarCoordinates.fullCutoffDifference (difference i) (future / 3) (2 * future / 3)) scale
  let momentumField := CollarCoordinates.gaussianSmoothedMomentum (tensor i) (tensorDifference i) left right scale
  have hsub : (fun p => tensor i p + tensorDifference i p - tensor i p) = tensorDifference i := by
    funext p
    exact add_sub_cancel_left _ _
  have hgerms := chart.fullExactSmoothedData_germs first second time htime
    (future / 3) (2 * future / 3) left right scale (hthreshold.trans_le hscale).ne'
    (reference i) (difference i) (joined i) (tensor i) (fun other => tensor i other + tensorDifference i other)
    (hequality i) coordinate htarget (Filter.EventuallyEq.symm hfirst) (Filter.EventuallyEq.symm hsecond)
    hfirstActual hsecondActual htimeNear
  dsimp only at hgerms
  rw [hsub] at hgerms
  refine chart.lower_margin_of_germs _ htarget hgerms ?_ (chart.chart.left_inv hsource)
  exact patch_bound leaf (CollarCoordinates.fullInverseTraceReversal leaf momentumField)
    (points i) past future gap (hstrict i scale hscale) htimePoint hpointSet hsplit

end

end JSPPenrose.SmoothInitialData
