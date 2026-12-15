import JSPPenrose.CommonCollarSeamMomentum
import JSPPenrose.CommonCollarSeamTrace

/-! Strictly negative expansion gives the required trace gain for the original collar profile. -/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NormalCollarData

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] {left right : ℝ} [Fact (left < right)]

omit [T2Space M] in
theorem common_strict_seam_conditions
    {surface : EmbeddedSurface M S} {data : SmoothInitialData M}
    (normal : surface.UnitNormalField data) (sign : HorizonSign)
    (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hbackward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (hcontained : ∀ point : S × Icc left right, timeFirstInclusion point ∈ collar.source)
    (hzero : ∀ point, collar (0, point) = surface.map point)
    (hvelocity : ∀ point, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun parameter => collar (parameter, point)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (normal.value point)))
    (lapse factor coefficient correction : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1)
    (hlapse : ContMDiff ProductCollar.model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff ProductCollar.model 𝓘(ℝ, ℝ) ∞ factor)
    (hcoefficient : ContMDiff ProductCollar.model 𝓘(ℝ, ℝ) ∞ coefficient)
    (hcorrection : ContMDiff ProductCollar.model 𝓘(ℝ, ℝ) ∞ correction)
    (hfield : ContMDiff ProductCollar.model (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
    (hpositive : ∀ point, 0 < lapse point)
    (hfactorZero : ∀ point, factor (point, 0) = 0)
    (hcoefficientZero : ∀ point, coefficient (point, 0) = normal.seamInitialCoefficient sign point)
    (hfieldZero : ∀ point, field (point, 0) = normal.signedStabilityDrift sign point)
    (hevolution : ∀ point, HasDerivAt (fun time => factor (point, time))
      (-lapse (point, 0) * coefficient (point, 0)) 0)
    (htrapped : ∀ point, normal.nullExpansion sign point < 0)
    (hleft : left < 0) (hright : 0 < right) (center : S) (coordinate : SurfacePoint)
    (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    let original := compactInitialData data collar hforward hbackward hcontained
    let joined := (ProductCollar.outwardCompactInitialData (left := left) (right := right) surface data lapse factor coefficient correction field
      hlapse hfactor
      hcoefficient hcorrection hfield (fun point => (hpositive point).ne')).affineSecondFundamental (-sign.factor) 0
    let chart := ProductCollar.interiorChart (left := left) (right := right) center
    let location := CollarCoordinates.leafInclusion 0 coordinate
    chart.metricInCoordinates joined location = chart.metricInCoordinates original location ∧
      (∀ index, chart.tensorComponents joined.traceReversedData.secondFundamentalForm location 0 index =
        chart.tensorComponents original.traceReversedData.secondFundamentalForm location 0 index) ∧
      0 < CollarCoordinates.fullNormalTrace (chart.metricInCoordinates original location)
        (fun row column => partialDerivative 0
          (fun other => chart.metricInCoordinates joined other row column -
            chart.metricInCoordinates original other row column) location) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  let original := compactInitialData data collar hforward hbackward hcontained
  have hnonzero : ∀ point, lapse point ≠ 0 := fun point => (hpositive point).ne'
  let constructed := ProductCollar.outwardCompactInitialData (left := left) (right := right) surface data lapse factor coefficient correction field
    hlapse hfactor hcoefficient hcorrection hfield hnonzero
  let joined := constructed.affineSecondFundamental (-sign.factor) 0
  let chart := ProductCollar.interiorChart (left := left) (right := right) center
  let location := CollarCoordinates.leafInclusion 0 coordinate
  let point := (chartAt SurfacePoint center).symm coordinate
  have hleaf : BoundaryModel.projection location ∈ (chartAt SurfacePoint center).target := by
    simpa [location, CollarCoordinates.leafInclusion, BoundaryModel.projection_inclusion] using hcoordinate
  have hfields := ProductCollar.outwardCompactInitialData_coordinates surface data lapse factor coefficient correction
    field hlapse hfactor hcoefficient hcorrection hfield hnonzero center
    (coordinate := location) hleaf
    (by simpa only [location, CollarCoordinates.leafInclusion_zero] using hleft)
    (by simpa only [location, CollarCoordinates.leafInclusion_zero] using hright)
  refine ⟨?_, ?_, ?_⟩
  · change chart.metricInCoordinates constructed location = chart.metricInCoordinates original location
    rw [hfields.1,
      ProductCollar.outwardCoordinateMetric_zero surface data lapse factor hlapse hfactor hnonzero
        hfactorZero center coordinate hcoordinate,
      compact_metric_zero normal collar hforward hbackward hcontained hzero hvelocity
        hleft hright center coordinate hcoordinate]
  · intro index
    exact common_traceReversed_normal_row normal sign collar hforward hbackward hcontained hzero hvelocity
      lapse factor coefficient correction field hlapse hfactor hcoefficient hcorrection hfield hnonzero
      hfactorZero hcoefficientZero hfieldZero hleft hright center coordinate hcoordinate index
  · have htrace := common_metric_normal_trace_jump normal collar hforward hbackward hcontained hzero hvelocity
      lapse factor coefficient correction field hlapse hfactor hcoefficient hcorrection hfield hnonzero
      hfactorZero (fun x => coefficient (x, 0)) hevolution hleft hright center coordinate hcoordinate
    change 0 < CollarCoordinates.fullNormalTrace (chart.metricInCoordinates original location)
      (fun row column => partialDerivative 0
        (fun other => chart.metricInCoordinates constructed other row column -
          chart.metricInCoordinates original other row column) location)
    rw [htrace]
    have hjump := normal.seam_mean_jump sign point
    change 0 < 2 * (2 * coefficient (point, 0) - normal.meanCurvature point)
    rw [hcoefficientZero, hjump]
    exact mul_pos (by norm_num) (neg_pos.mpr (htrapped point))

end

end JSPPenrose.NormalCollarData
