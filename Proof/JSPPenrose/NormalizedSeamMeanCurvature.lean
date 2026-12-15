import JSPPenrose.SeamJetBasics
import JSPPenrose.CollarLeafRestriction
import JSPPenrose.InteriorEllipticChart
import JSPPenrose.FullMetricPrincipalPart

/-!
Mean curvature in coordinates whose normal row is normalized only on the
seam. Tangential derivatives of that row vanish on the seam. Normal and
mixed metric derivatives away from the seam remain unrestricted.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Filter
open scoped ContDiff Topology

theorem tangential_partial_zero_of_constant_seam
    {function : SpatialPoint → ℝ} {point : SurfacePoint} {value : ℝ}
    (hfunction : DifferentiableAt ℝ function (leafInclusion 0 point))
    (hconstant : leafRestriction 0 function =ᶠ[𝓝 point] (fun _ => value))
    (index : Fin 2) :
    partialDerivative index.succ function (leafInclusion 0 point) = 0 := by
  rw [← partialDerivative_leafRestriction hfunction index]
  unfold SurfaceCalculus.partialDerivative
  rw [hconstant.fderiv_eq (𝕜 := ℝ)]
  simp

end

end JSPPenrose.CollarCoordinates

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold Matrix
open scoped BigOperators ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem normalized_seam_tangential_metric_partial
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (point : SurfacePoint)
    (hpoint : CollarCoordinates.leafInclusion 0 point ∈ chart.chart.target)
    (hrow : ∀ index : SpatialIndex,
      (fun other : SurfacePoint => chart.metricInCoordinates data
        (CollarCoordinates.leafInclusion 0 other) 0 index) =ᶠ[𝓝 point]
          (fun _ => if index = 0 then (1 : ℝ) else 0))
    (direction : Fin 2) (index : SpatialIndex) :
    partialDerivative direction.succ
      (fun other => chart.metricInCoordinates data other 0 index)
        (CollarCoordinates.leafInclusion 0 point) = 0 := by
  exact CollarCoordinates.tangential_partial_zero_of_constant_seam
    ((chart.metricEntry_contDiffAt data 0 index hpoint).differentiableAt (by simp))
    (hrow index) direction

theorem normalized_seam_connection_pairing
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (point : SurfacePoint)
    (hpoint : CollarCoordinates.leafInclusion 0 point ∈ chart.chart.target)
    (hrow : ∀ index : SpatialIndex,
      (fun other : SurfacePoint => chart.metricInCoordinates data
        (CollarCoordinates.leafInclusion 0 other) 0 index) =ᶠ[𝓝 point]
          (fun _ => if index = 0 then (1 : ℝ) else 0))
    (first second : Fin 2) :
    data.metric.inner (chart.chart.symm (CollarCoordinates.leafInclusion 0 point))
      (data.connection (chart.coordinateVector 0)
        (chart.chart.symm (CollarCoordinates.leafInclusion 0 point))
        (chart.coordinateVector first.succ
          (chart.chart.symm (CollarCoordinates.leafInclusion 0 point))))
      (chart.coordinateVector second.succ
        (chart.chart.symm (CollarCoordinates.leafInclusion 0 point))) =
      partialDerivative 0
        (fun other => chart.metricInCoordinates data other first.succ second.succ)
          (CollarCoordinates.leafInclusion 0 point) / 2 := by
  have hcolumn (i : Fin 2) : (fun other => chart.metricInCoordinates data other i.succ 0) =
      (fun other => chart.metricInCoordinates data other 0 i.succ) := by
    funext other
    exact chart.metricInCoordinates_symmetric data other i.succ 0
  rw [chart.connection_coordinate_pairing data first.succ 0 second.succ hpoint,
    hcolumn first, hcolumn second, chart.normalized_seam_tangential_metric_partial data point hpoint hrow,
    chart.normalized_seam_tangential_metric_partial data point hpoint hrow,
    zero_add, sub_zero]

theorem normalized_seam_meanCurvature
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
    [IsManifold (𝓡 2) ∞ S] (surface : EmbeddedSurface M S) (surfacePoint : S)
    (point : SurfacePoint)
    (hpoint : CollarCoordinates.leafInclusion 0 point ∈ chart.chart.target)
    (hsurface : surface.map surfacePoint =
      chart.chart.symm (CollarCoordinates.leafInclusion 0 point))
    (hrow : ∀ index : SpatialIndex,
      (fun other : SurfacePoint => chart.metricInCoordinates data
        (CollarCoordinates.leafInclusion 0 other) 0 index) =ᶠ[𝓝 point]
          (fun _ => if index = 0 then (1 : ℝ) else 0)) :
    surface.meanCurvature data (chart.coordinateVector 0) surfacePoint =
      CollarCoordinates.gaussianNormalTrace
        (fun first second => chart.metricInCoordinates data
          (CollarCoordinates.leafInclusion 0 point) first.succ second.succ)
        (fun first second => partialDerivative 0
          (fun other => chart.metricInCoordinates data other first.succ second.succ)
            (CollarCoordinates.leafInclusion 0 point)) / 2 := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let coordinate := CollarCoordinates.leafInclusion 0 point
  let leaf : CollarCoordinates.LeafMatrix := fun first second =>
    chart.metricInCoordinates data coordinate first.succ second.succ
  have hmetric : chart.metricInCoordinates data coordinate =
      CollarCoordinates.blockTensor 1 0 leaf := by
    ext first second
    refine Fin.cases ?_ (fun first => ?_) first
    · refine Fin.cases ?_ (fun second => ?_) second
      · simpa only [CollarCoordinates.blockTensor_zero_zero, ite_true]
          using (hrow 0).eq_of_nhds
      · simpa only [CollarCoordinates.blockTensor_zero_succ, Pi.zero_apply,
          Fin.succ_ne_zero, ite_false] using (hrow second.succ).eq_of_nhds
    · refine Fin.cases ?_ (fun second => rfl) second
      rw [chart.metricInCoordinates_symmetric data coordinate first.succ 0]
      have hvalue := (hrow first.succ).eq_of_nhds
      simpa only [CollarCoordinates.blockTensor_succ_zero, Pi.zero_apply,
        Fin.succ_ne_zero, ite_false] using hvalue
  have hleafDet : leaf.det ≠ 0 := by
    have hdet := (chart.metricInCoordinates_posDef data hpoint).det_pos.ne'
    rw [hmetric] at hdet
    rw [show (1:ℝ) = 1 ^ 2 by norm_num] at hdet
    change (CollarCoordinates.blockMetric (fun _ => 1) (fun _ => leaf) coordinate).det ≠ 0 at hdet
    simpa only [CollarCoordinates.blockMetric_det, one_pow, one_mul] using hdet
  have hinverse : (chart.metricInCoordinates data coordinate)⁻¹ =
      CollarCoordinates.blockTensor 1 0 leaf⁻¹ := by
    rw [hmetric]
    simpa only [CollarCoordinates.blockMetric, CollarCoordinates.blockInverse,
      one_pow, inv_one] using
      CollarCoordinates.blockMetric_inverse (fun _ => (1 : ℝ))
        (fun _ => leaf) coordinate one_ne_zero hleafDet
  have htrace := MetricContraction.linearMap_trace_eq_inverse_gram
    (chart.coordinateBasis hpoint)
    (data.connection (chart.coordinateVector 0) (chart.chart.symm coordinate)).toLinearMap
  rw [chart.gram_coordinateBasis data hpoint] at htrace
  simp only [← chart.coordinateVector_eq_basis] at htrace
  rw [surface.meanCurvature_eq data (chart.coordinateVector 0) surfacePoint,
    hsurface, htrace]
  have hnormal : data.metric.inner (chart.chart.symm coordinate)
      (chart.coordinateVector 0 (chart.chart.symm coordinate))
      (data.connection (chart.coordinateVector 0) (chart.chart.symm coordinate)
        (chart.coordinateVector 0 (chart.chart.symm coordinate))) =
    data.metric.inner (chart.chart.symm coordinate)
      (data.connection (chart.coordinateVector 0) (chart.chart.symm coordinate)
        (chart.coordinateVector 0 (chart.chart.symm coordinate)))
      (chart.coordinateVector 0 (chart.chart.symm coordinate)) := data.metric.symm _ _ _
  rw [hnormal]
  change (∑ first : SpatialIndex, ∑ second : SpatialIndex,
    (chart.metricInCoordinates data coordinate)⁻¹ first second *
      data.metric.inner (chart.chart.symm coordinate)
        (data.connection (chart.coordinateVector 0) (chart.chart.symm coordinate)
          (chart.coordinateVector first (chart.chart.symm coordinate)))
        (chart.coordinateVector second (chart.chart.symm coordinate))) -
      data.metric.inner (chart.chart.symm coordinate)
        (data.connection (chart.coordinateVector 0) (chart.chart.symm coordinate)
          (chart.coordinateVector 0 (chart.chart.symm coordinate)))
        (chart.coordinateVector 0 (chart.chart.symm coordinate)) = _
  rw [hinverse]
  dsimp only [coordinate]
  simp only [Fin.sum_univ_succ, CollarCoordinates.blockTensor_zero_zero,
    CollarCoordinates.blockTensor_zero_succ, CollarCoordinates.blockTensor_succ_zero,
    CollarCoordinates.blockTensor_succ_succ, Pi.zero_apply, one_mul, zero_mul,
    Fin.sum_univ_zero, add_zero, zero_add, chart.normalized_seam_connection_pairing data point hpoint hrow,
    CollarCoordinates.gaussianNormalTrace]
  norm_num
  ring

theorem normalized_seam_meanCurvature_difference
    (chart : SmoothCoordinateChart M) (referenceData joinedData : SmoothInitialData M)
    {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
    [IsManifold (𝓡 2) ∞ S] (surface : EmbeddedSurface M S) (surfacePoint : S)
    (point : SurfacePoint)
    (hpoint : CollarCoordinates.leafInclusion 0 point ∈ chart.chart.target)
    (hsurface : surface.map surfacePoint =
      chart.chart.symm (CollarCoordinates.leafInclusion 0 point))
    (hreferenceRow : ∀ index : SpatialIndex,
      (fun other : SurfacePoint => chart.metricInCoordinates referenceData
        (CollarCoordinates.leafInclusion 0 other) 0 index) =ᶠ[𝓝 point]
          (fun _ => if index = 0 then (1 : ℝ) else 0))
    (hjoinedRow : ∀ index : SpatialIndex,
      (fun other : SurfacePoint => chart.metricInCoordinates joinedData
        (CollarCoordinates.leafInclusion 0 other) 0 index) =ᶠ[𝓝 point]
          (fun _ => if index = 0 then (1 : ℝ) else 0))
    (hmatch : chart.metricInCoordinates joinedData (CollarCoordinates.leafInclusion 0 point) =
      chart.metricInCoordinates referenceData (CollarCoordinates.leafInclusion 0 point)) :
    surface.meanCurvature joinedData (chart.coordinateVector 0) surfacePoint -
        surface.meanCurvature referenceData (chart.coordinateVector 0) surfacePoint =
      CollarCoordinates.gaussianNormalTrace
        (fun first second => chart.metricInCoordinates referenceData
          (CollarCoordinates.leafInclusion 0 point) first.succ second.succ)
        (fun first second =>
          partialDerivative 0
            (fun other => chart.metricInCoordinates joinedData other first.succ second.succ)
              (CollarCoordinates.leafInclusion 0 point) -
          partialDerivative 0
            (fun other => chart.metricInCoordinates referenceData other first.succ second.succ)
              (CollarCoordinates.leafInclusion 0 point)) / 2 := by
  rw [chart.normalized_seam_meanCurvature joinedData surface surfacePoint point
    hpoint hsurface hjoinedRow,
    chart.normalized_seam_meanCurvature referenceData surface surfacePoint point
    hpoint hsurface hreferenceRow, hmatch]
  simp only [CollarCoordinates.gaussianNormalTrace, mul_sub, Finset.sum_sub_distrib]
  ring

theorem normalized_seam_full_trace_jump_pos
    (chart : SmoothCoordinateChart M) (referenceData joinedData : SmoothInitialData M)
    {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
    [IsManifold (𝓡 2) ∞ S] (surface : EmbeddedSurface M S) (surfacePoint : S)
    (point : SurfacePoint)
    (hpoint : CollarCoordinates.leafInclusion 0 point ∈ chart.chart.target)
    (hsurface : surface.map surfacePoint =
      chart.chart.symm (CollarCoordinates.leafInclusion 0 point))
    (hreferenceRow : ∀ index : SpatialIndex,
      (fun other : SurfacePoint => chart.metricInCoordinates referenceData
        (CollarCoordinates.leafInclusion 0 other) 0 index) =ᶠ[𝓝 point]
          (fun _ => if index = 0 then (1 : ℝ) else 0))
    (hjoinedRow : ∀ index : SpatialIndex,
      (fun other : SurfacePoint => chart.metricInCoordinates joinedData
        (CollarCoordinates.leafInclusion 0 other) 0 index) =ᶠ[𝓝 point]
          (fun _ => if index = 0 then (1 : ℝ) else 0))
    (leaf : CollarCoordinates.LeafMatrix)
    (hmetric : chart.metricInCoordinates referenceData (CollarCoordinates.leafInclusion 0 point) =
      CollarCoordinates.blockTensor 1 0 leaf)
    (hmatch : chart.metricInCoordinates joinedData (CollarCoordinates.leafInclusion 0 point) =
      chart.metricInCoordinates referenceData (CollarCoordinates.leafInclusion 0 point))
    (hstrict : surface.meanCurvature referenceData (chart.coordinateVector 0) surfacePoint <
      surface.meanCurvature joinedData (chart.coordinateVector 0) surfacePoint) :
    0 < CollarCoordinates.fullNormalTrace
      (chart.metricInCoordinates referenceData (CollarCoordinates.leafInclusion 0 point))
      (tensorPartialDerivative 0 (chart.metricInCoordinates joinedData)
          (CollarCoordinates.leafInclusion 0 point) -
        tensorPartialDerivative 0 (chart.metricInCoordinates referenceData)
          (CollarCoordinates.leafInclusion 0 point)) := by
  have hleafDet : leaf.det ≠ 0 := by
    have hdet := (chart.metricInCoordinates_posDef referenceData hpoint).det_pos.ne'
    rw [hmetric] at hdet
    rw [show (1:ℝ) = 1 ^ 2 by norm_num] at hdet
    change (CollarCoordinates.blockMetric (fun _ => 1) (fun _ => leaf)
      (CollarCoordinates.leafInclusion 0 point)).det ≠ 0 at hdet
    simpa only [CollarCoordinates.blockMetric_det, one_pow, one_mul] using hdet
  have hmean := chart.normalized_seam_meanCurvature_difference referenceData joinedData
    surface surfacePoint point hpoint hsurface hreferenceRow hjoinedRow hmatch
  rw [hmetric] at hmean ⊢
  simp only [CollarCoordinates.blockTensor_succ_succ] at hmean
  rw [CollarCoordinates.fullNormalTrace_at_gaussian_seam leaf hleafDet]
  change 0 < CollarCoordinates.gaussianNormalTrace leaf
    (fun first second =>
      partialDerivative 0
        (fun other => chart.metricInCoordinates joinedData other first.succ second.succ)
          (CollarCoordinates.leafInclusion 0 point) -
      partialDerivative 0
        (fun other => chart.metricInCoordinates referenceData other first.succ second.succ)
          (CollarCoordinates.leafInclusion 0 point))
  linarith only [hmean, hstrict]

end

end JSPPenrose.SmoothCoordinateChart

namespace JSPPenrose.EmbeddedSurface.UnitNormalField

noncomputable section

open Bundle Filter Manifold
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem meanCurvature_normalized_seam
    {surface : EmbeddedSurface M S} {data : SmoothInitialData M}
    (normal : surface.UnitNormalField data) (surfacePoint : S)
    (chart : SmoothCoordinateChart M) (point : SurfacePoint)
    (hpoint : CollarCoordinates.leafInclusion 0 point ∈ chart.chart.target)
    (hsurface : surface.map surfacePoint =
      chart.chart.symm (CollarCoordinates.leafInclusion 0 point))
    (hrow : ∀ index : SpatialIndex,
      (fun other : SurfacePoint => chart.metricInCoordinates data
        (CollarCoordinates.leafInclusion 0 other) 0 index) =ᶠ[𝓝 point]
          (fun _ => if index = 0 then (1 : ℝ) else 0))
    (hnormal : ∀ᶠ other in 𝓝 surfacePoint,
      chart.coordinateVector 0 (surface.map other) = normal.value other) :
    normal.meanCurvature surfacePoint =
      CollarCoordinates.gaussianNormalTrace
        (fun first second => chart.metricInCoordinates data
          (CollarCoordinates.leafInclusion 0 point) first.succ second.succ)
        (fun first second => partialDerivative 0
          (fun other => chart.metricInCoordinates data other first.succ second.succ)
            (CollarCoordinates.leafInclusion 0 point)) / 2 := by
  have hsource : surface.map surfacePoint ∈ chart.chart.source := by
    rw [hsurface]
    exact chart.chart.map_target hpoint
  rw [normal.meanCurvature_eq_of_extension surfacePoint (chart.coordinateVector 0)
    ((chart.coordinateVector_smoothAt 0 hsource).mdifferentiableAt (by simp)) hnormal]
  exact chart.normalized_seam_meanCurvature data surface surfacePoint point hpoint hsurface hrow

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
