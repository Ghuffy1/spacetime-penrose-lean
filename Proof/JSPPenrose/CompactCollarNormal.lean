module

public import JSPPenrose.CompactCollarCoordinateForms
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
The reciprocal-lapse unit normal on the actual compact recharted collar.
The inclusion differential is invertible everywhere, including both
interval endpoints with their genuine oriented tangent coordinates.
The normal points in the increasing-time direction when the lapse is positive.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
  {left right : ℝ} [Fact (left < right)]

local instance compactNormalProductChartedSpace :
    ChartedSpace (SurfacePoint × EuclideanHalfSpace 1) (S × Set.Icc left right) :=
  @prodChartedSpace SurfacePoint _ S _ _ (EuclideanHalfSpace 1) _ (Set.Icc left right) _
    (instIccChartedSpace left right)

local instance compactNormalProductIsManifold :
    IsManifold intervalProductModel ∞ (S × Set.Icc left right) :=
  IsManifold.prod S (Set.Icc left right)

local instance : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
local instance : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold

theorem rechartedInclusion_differential_isInvertible (point : S × Set.Icc left right) :
    (mfderiv (𝓡∂ 3) model rechartedInclusion point).IsInvertible := by
  let derivative := mfderiv (𝓡∂ 3) model rechartedInclusion point
  have hinjective : Function.Injective derivative := rechartedInclusion_differential_injective point
  have hdimension : Module.finrank ℝ (SpatialTangent point) =
      Module.finrank ℝ (Tangent (rechartedInclusion point)) := by
    change Module.finrank ℝ SpatialPoint = Module.finrank ℝ (SurfacePoint × ℝ)
    simp [SpatialPoint, SurfacePoint]
  let equivalence := derivative.toLinearMap.linearEquivOfInjective hinjective hdimension
  refine ⟨equivalence.toContinuousLinearEquiv, ?_⟩
  ext vector
  rfl

def compactNormal (lapse : S × ℝ → ℝ) : SpatialVectorField (S × Set.Icc left right) :=
  VectorField.mpullback (𝓡∂ 3) model rechartedInclusion (normal lapse)

def compactLeafVector (point : S × Set.Icc left right) (vector : SurfaceTangent point.1) :
    SpatialTangent point :=
  (mfderiv (𝓡∂ 3) model rechartedInclusion point).inverse (vector, 0)

def compactSlice (time : Set.Icc left right) (point : S) : S × Set.Icc left right :=
  compactHalfSpaceDiffeomorph (point, time)

theorem compactSlice_apply (time : Set.Icc left right) (point : S) :
    compactSlice time point = (point, time) := rfl

theorem compactSlice_smooth (time : Set.Icc left right) :
    ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (compactSlice (S := S) time) :=
  compactHalfSpaceDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

theorem compactSlice_differential (time : Set.Icc left right) (point : S)
    (vector : SurfaceTangent point) :
    mfderiv (𝓡 2) (𝓡∂ 3) (compactSlice time) point vector =
      compactLeafVector (point, time) vector := by
  have hcomposition : rechartedInclusion ∘ compactSlice (S := S) time =
      (fun other : S => (other, time.val)) := rfl
  have hchain := congrArg (fun derivative => derivative vector)
    (mfderiv_comp point (rechartedInclusion_smooth.contMDiffAt.mdifferentiableAt (by simp))
      ((compactSlice_smooth time).contMDiffAt.mdifferentiableAt (by simp)))
  rw [hcomposition, mfderiv_prod_left] at hchain
  change (vector, (0 : ℝ)) = mfderiv (𝓡∂ 3) model rechartedInclusion (point, time)
    (mfderiv (𝓡 2) (𝓡∂ 3) (compactSlice time) point vector) at hchain
  apply (rechartedInclusion_differential_isInvertible (point, time)).injective
  change mfderiv (𝓡∂ 3) model rechartedInclusion (point, time)
    (mfderiv (𝓡 2) (𝓡∂ 3) (compactSlice time) point vector) =
      mfderiv (𝓡∂ 3) model rechartedInclusion (point, time)
        ((mfderiv (𝓡∂ 3) model rechartedInclusion (point, time)).inverse (vector, 0))
  rw [(rechartedInclusion_differential_isInvertible (point, time)).self_apply_inverse]
  exact hchain.symm

theorem inclusion_compactNormal (lapse : S × ℝ → ℝ) (point : S × Set.Icc left right) :
    mfderiv (𝓡∂ 3) model rechartedInclusion point (compactNormal lapse point) =
      normal lapse (rechartedInclusion point) := by
  change mfderiv (𝓡∂ 3) model rechartedInclusion point
    ((mfderiv (𝓡∂ 3) model rechartedInclusion point).inverse
      (normal lapse (rechartedInclusion point))) = _
  exact (rechartedInclusion_differential_isInvertible point).self_apply_inverse _

theorem inclusion_compactLeafVector (point : S × Set.Icc left right) (vector : SurfaceTangent point.1) :
    mfderiv (𝓡∂ 3) model rechartedInclusion point (compactLeafVector point vector) = (vector, 0) :=
  (rechartedInclusion_differential_isInvertible point).self_apply_inverse _

theorem compactNormal_smooth (lapse : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse) (hpositive : ∀ point, lapse point ≠ 0) :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun point : S × Set.Icc left right => TotalSpace.mk' SpatialPoint point (compactNormal lapse point)) := by
  have hnormal : ContMDiff model model.tangent ∞
      (fun point : S × ℝ => TotalSpace.mk' (SurfacePoint × ℝ) point (normal lapse point)) :=
    fun point => normal_smoothAt (hlapse point) (hpositive point)
  exact hnormal.mpullback_vectorField rechartedInclusion_smooth
    rechartedInclusion_differential_isInvertible (by simp)

variable (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
  (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
  (field : (point : S × ℝ) → SurfaceTangent point.1)
  (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
  (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
  (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
  (hnormalCorrection : ContMDiff model 𝓘(ℝ, ℝ) ∞ normalCorrection)
  (hfield : ContMDiff model (𝓡 2).tangent ∞
    (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
  (hpositive : ∀ point, lapse point ≠ 0) [CompactSpace S]

theorem compactNormal_metric_unit (point : S × Set.Icc left right) :
    (compactInitialData surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive).metric.inner point
      (compactNormal lapse point) (compactNormal lapse point) = 1 := by
  rw [compactInitialData_metric_apply, inclusion_compactNormal]
  exact metricForm_normal surface data lapse factor _ (hpositive _)

theorem compactNormal_metric_orthogonal (point : S × Set.Icc left right)
    (vector : SurfaceTangent point.1) :
    (compactInitialData surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive).metric.inner point
      (compactNormal lapse point) (compactLeafVector point vector) = 0 := by
  rw [compactInitialData_metric_apply, inclusion_compactNormal, inclusion_compactLeafVector]
  exact metricForm_normal_tangent surface data lapse factor _ vector

theorem compactNormal_metric_slice (time : Set.Icc left right) (point : S)
    (vector : SurfaceTangent point) :
    (compactInitialData surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive).metric.inner (point, time)
      (compactNormal lapse (point, time))
      (mfderiv (𝓡 2) (𝓡∂ 3) (compactSlice time) point vector) = 0 := by
  rw [compactSlice_differential]
  exact compactNormal_metric_orthogonal surface data lapse factor coefficient normalCorrection field
    hlapse hfactor hcoefficient hnormalCorrection hfield hpositive _ vector

theorem compactNormal_tensor_normal (point : S × Set.Icc left right) :
    (compactInitialData surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive).secondFundamentalForm point
      (compactNormal lapse point) (compactNormal lapse point) =
        coefficient (rechartedInclusion point) + normalCorrection (rechartedInclusion point) /
          lapse (rechartedInclusion point) := by
  change tensorForm surface data lapse factor coefficient normalCorrection field (rechartedInclusion point)
    (mfderiv (𝓡∂ 3) model rechartedInclusion point (compactNormal lapse point))
    (mfderiv (𝓡∂ 3) model rechartedInclusion point (compactNormal lapse point)) = _
  rw [inclusion_compactNormal]
  exact tensorForm_normal surface data lapse factor coefficient normalCorrection field _ (hpositive _)

theorem compactNormal_tensor_mixed (point : S × Set.Icc left right)
    (vector : SurfaceTangent point.1) :
    (compactInitialData surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive).secondFundamentalForm point
      (compactNormal lapse point) (compactLeafVector point vector) =
        surface.inducedMetric data point.1 (field (rechartedInclusion point)) vector := by
  change tensorForm surface data lapse factor coefficient normalCorrection field (rechartedInclusion point)
    (mfderiv (𝓡∂ 3) model rechartedInclusion point (compactNormal lapse point))
    (mfderiv (𝓡∂ 3) model rechartedInclusion point (compactLeafVector point vector)) = _
  rw [inclusion_compactNormal, inclusion_compactLeafVector]
  exact tensorForm_normal_tangent surface data lapse factor coefficient normalCorrection field _ (hpositive _) vector

theorem compactNormal_eq_inverseDifferential (center : S) {coordinate : SpatialPoint}
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target)
    (hleft : left < coordinate 0) (hright : coordinate 0 < right) :
    let chart := interiorChart (left := left) (right := right) center
    compactNormal lapse (chart.chart.symm coordinate) =
      chart.inverseDifferential coordinate (CollarCoordinates.unitNormal (scalarCoordinates center lapse) coordinate) := by
  let chart := interiorChart (left := left) (right := right) center
  let point := chart.chart.symm coordinate
  have htarget : coordinate ∈ chart.chart.target := by
    rw [interiorChart_target]
    exact ⟨hcoordinate, hleft, hright⟩
  have hsource : point.1 ∈ (chartAt SurfacePoint center).source ∧
      left < point.2.val ∧ point.2.val < right := by
    have h := chart.chart.map_target htarget
    change point ∈ (interiorChart (left := left) (right := right) center).chart.source at h
    rwa [interiorChart_source] at h
  have hvector := inclusion_coordinateVector center point hsource.1 hsource.2.1 hsource.2.2 0
  rw [chart.coordinateVector_in_chart 0 htarget] at hvector
  have hnormalCoordinates : CollarCoordinates.unitNormal (scalarCoordinates center lapse) coordinate =
      (scalarCoordinates center lapse coordinate)⁻¹ • spatialDirection 0 := by
    ext index
    exact Fin.cases (by simp [CollarCoordinates.unitNormal, spatialDirection])
      (fun index => by simp [CollarCoordinates.unitNormal, spatialDirection]) index
  apply (rechartedInclusion_differential_isInvertible point).injective
  rw [inclusion_compactNormal, hnormalCoordinates, map_smul, map_smul, hvector]
  have hvalue := inclusion_inverseChart_value center hleft hright
  rw [hvalue]
  change normal lapse (coordinatePoint center coordinate) =
    (lapse (coordinatePoint center coordinate))⁻¹ • timeField (coordinatePoint center coordinate)
  change ((0 : SurfaceTangent (coordinatePoint center coordinate).1),
      (lapse (coordinatePoint center coordinate))⁻¹) =
    ((lapse (coordinatePoint center coordinate))⁻¹ •
        (0 : SurfaceTangent (coordinatePoint center coordinate).1),
      (lapse (coordinatePoint center coordinate))⁻¹ * 1)
  simp only [smul_zero, mul_one]

end

end JSPPenrose.ProductCollar
