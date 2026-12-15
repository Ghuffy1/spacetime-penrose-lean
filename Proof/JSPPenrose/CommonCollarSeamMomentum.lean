import JSPPenrose.CommonCollarOriginalMomentum
import JSPPenrose.OutwardCollarCoordinateSeam

/-!
The actual original data and the signed, outward-oriented constructed
collar have equal trace-reversed normal rows in the same compact chart.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 690000

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem traceReversed_tensorComponents (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {coordinate : SpatialPoint} (hcoordinate : coordinate ∈ chart.chart.target) :
    chart.tensorComponents data.traceReversedData.secondFundamentalForm coordinate =
      CollarCoordinates.fullTraceReversedField (chart.metricInCoordinates data)
        (chart.tensorInCoordinates data) coordinate := by
  have htrace := chart.intrinsicTrace_eq_coordinates data data.secondFundamentalForm hcoordinate
  ext row column
  simp only [tensorComponents, SmoothInitialData.traceReversedData_apply,
    CollarCoordinates.fullTraceReversedField, htrace, tensorComponents_secondFundamentalForm,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, metricInCoordinates, tensorInCoordinates]

theorem traceReversed_affine_tensorComponents (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (scale : ℝ) (coordinate : SpatialPoint) :
    chart.tensorComponents (data.affineSecondFundamental scale 0).traceReversedData.secondFundamentalForm coordinate =
      scale • chart.tensorComponents data.traceReversedData.secondFundamentalForm coordinate := by
  ext row column
  exact data.traceReversed_affine_scale_apply scale (chart.chart.symm coordinate) _ _

end

end JSPPenrose.SmoothCoordinateChart

namespace JSPPenrose.NormalCollarData

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] {left right : ℝ} [Fact (left < right)]

omit [T2Space M] in
theorem common_traceReversed_normal_row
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
    (hpositive : ∀ point, lapse point ≠ 0)
    (hfactorZero : ∀ point, factor (point, 0) = 0)
    (hcoefficientZero : ∀ point, coefficient (point, 0) = normal.seamInitialCoefficient sign point)
    (hfieldZero : ∀ point, field (point, 0) = normal.signedStabilityDrift sign point)
    (hleft : left < 0) (hright : 0 < right) (center : S) (coordinate : SurfacePoint)
    (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) (index : SpatialIndex) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    let original := compactInitialData data collar hforward hbackward hcontained
    let attached := (ProductCollar.outwardCompactInitialData surface data lapse factor coefficient correction field
      hlapse hfactor hcoefficient hcorrection hfield hpositive).affineSecondFundamental (-sign.factor) 0
    let chart := ProductCollar.interiorChart (left := left) (right := right) center
    chart.tensorComponents attached.traceReversedData.secondFundamentalForm
      (CollarCoordinates.leafInclusion 0 coordinate) 0 index =
        chart.tensorComponents original.traceReversedData.secondFundamentalForm
          (CollarCoordinates.leafInclusion 0 coordinate) 0 index := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  let constructed := ProductCollar.outwardCompactInitialData (left := left) (right := right) surface data lapse factor coefficient correction field
    hlapse hfactor hcoefficient hcorrection hfield hpositive
  let chart := ProductCollar.interiorChart (left := left) (right := right) center
  let location := CollarCoordinates.leafInclusion 0 coordinate
  let point := (chartAt SurfacePoint center).symm coordinate
  have htarget : location ∈ chart.chart.target := by
    rw [ProductCollar.interiorChart_target]
    rw [mem_ofPred, CollarCoordinates.leafInclusion_zero]
    simpa only [location, CollarCoordinates.leafInclusion,
      zero_smul, add_zero, BoundaryModel.projection_inclusion] using
      And.intro hcoordinate (And.intro hleft hright)
  have hleaf : BoundaryModel.projection location ∈ (chartAt SurfacePoint center).target := by
    simpa only [location, CollarCoordinates.leafInclusion, map_add, map_smul,
      zero_smul, map_zero, zero_add, add_zero, BoundaryModel.projection_inclusion] using hcoordinate
  have hcoordinates := ProductCollar.outwardCompactInitialData_coordinates surface data lapse factor coefficient
    correction field hlapse hfactor hcoefficient hcorrection hfield hpositive center
    (coordinate := location) hleaf
    (by simpa only [location, CollarCoordinates.leafInclusion_zero] using hleft)
    (by simpa only [location, CollarCoordinates.leafInclusion_zero] using hright)
  have hreverse := chart.traceReversed_tensorComponents constructed htarget
  dsimp only
  erw [chart.traceReversed_affine_tensorComponents constructed (-sign.factor) location, hreverse]
  change ((-sign.factor) • CollarCoordinates.fullTraceReversedField (chart.metricInCoordinates constructed)
    (chart.tensorInCoordinates constructed) location) 0 index = _
  have hentry : CollarCoordinates.fullTraceReversedField (chart.metricInCoordinates constructed)
      (chart.tensorInCoordinates constructed) location =
      CollarCoordinates.fullTraceReversedField
        (ProductCollar.outwardCoordinateMetric surface data center lapse factor hlapse hpositive)
        (ProductCollar.outwardCoordinateTensor surface data center lapse factor coefficient correction field
          hlapse hpositive) location := by
    change chart.tensorInCoordinates constructed location -
        CollarCoordinates.fullTensorTrace (chart.metricInCoordinates constructed location)
          (chart.tensorInCoordinates constructed location) • chart.metricInCoordinates constructed location = _
    erw [hcoordinates.1, hcoordinates.2]
    rfl
  erw [hentry, ProductCollar.outwardCoordinateMomentum_row surface data lapse factor coefficient correction field
    hlapse hfactor hpositive hfactorZero center coordinate hcoordinate (-sign.factor) index,
    compact_original_momentum_row normal collar hforward hbackward hcontained hzero hvelocity
      hleft hright center coordinate hcoordinate index]
  refine Fin.cases ?_ (fun index => ?_) index
  · simp only [Fin.cases_zero, hcoefficientZero, neg_mul, mul_neg, neg_neg]
    have hrow := normal.seamInitialCoefficient_normal_row sign point
    rw [normal.traceReversed_normal_normal] at hrow
    exact hrow
  · simp only [Fin.cases_succ, hfieldZero, neg_neg]
    simpa only [neg_neg, normal.traceReversed_normal_tangent] using normal.signedStabilityDrift_normal_row sign point
      (EmbeddedSurface.surfaceCoordinateVector center index point)

end

end JSPPenrose.NormalCollarData
