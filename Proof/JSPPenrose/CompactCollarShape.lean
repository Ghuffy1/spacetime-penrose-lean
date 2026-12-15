import JSPPenrose.CompactCollarSecondFundamental
import Mathlib.LinearAlgebra.Basis.Bilinear

/-!
The actual compact collar second fundamental form on arbitrary leaf
tangent vectors. Its sum with the induced initial-data tensor vanishes.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
  {left right : ℝ} [Fact (left < right)]

local instance compactCollarShapeInstance0 : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
local instance compactCollarShapeInstance1 : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold

variable [CompactSpace S]
  (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
  (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
  (field : (point : S × ℝ) → SurfaceTangent point.1)
  (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
  (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
  (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
  (hnormalCorrection : ContMDiff model 𝓘(ℝ, ℝ) ∞ normalCorrection)
  (hfield : ContMDiff model (𝓡 2).tangent ∞
    (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
  (hpositive : ∀ point, lapse point ≠ 0)

theorem compactSliceSecondFundamentalForm_apply (point : S × Set.Icc left right)
    (hleft : left < point.2.val) (hright : point.2.val < right)
    (hevolution : deriv (fun time => factor (point.1, time)) point.2.val =
      -lapse (point.1, point.2.val) * coefficient (point.1, point.2.val))
    (first second : SurfaceTangent point.1) :
    compactSliceSecondFundamentalForm surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive point first second =
      -coefficient (point.1, point.2.val) * Real.exp (2 * factor (point.1, point.2.val)) *
        surface.inducedMetric data point.1 first second := by
  classical
  let chart := interiorChart (left := left) (right := right) point.1
  let coordinate := chart.chart point
  have hsource : point ∈ chart.chart.source := by
    change point ∈ (interiorChart (left := left) (right := right) point.1).chart.source
    rw [interiorChart_source]
    exact ⟨mem_chart_source SurfacePoint point.1, hleft, hright⟩
  have hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint point.1).target := by
    change (chartAt SurfacePoint point.1) point.1 ∈ (chartAt SurfacePoint point.1).target
    exact (chartAt SurfacePoint point.1).map_source (mem_chart_source SurfacePoint point.1)
  have htime : coordinate 0 = point.2.val := rfl
  have hnative : coordinatePoint point.1 coordinate = (point.1, point.2.val) := by
    apply Prod.ext
    · change (chartAt SurfacePoint point.1).symm ((chartAt SurfacePoint point.1) point.1) = point.1
      exact (chartAt SurfacePoint point.1).left_inv (mem_chart_source SurfacePoint point.1)
    · rfl
  have hx : (chartAt SurfacePoint point.1).symm (BoundaryModel.projection coordinate) = point.1 :=
    congrArg Prod.fst hnative
  have hentry (i j : Fin 2) :
      compactSliceSecondFundamentalForm surface data lapse factor coefficient normalCorrection field
          hlapse hfactor hcoefficient hnormalCorrection hfield hpositive point
          (EmbeddedSurface.surfaceCoordinateVector point.1 i point.1)
          (EmbeddedSurface.surfaceCoordinateVector point.1 j point.1) =
        -coefficient (point.1, point.2.val) * Real.exp (2 * factor (point.1, point.2.val)) *
          surface.inducedMetric data point.1
            (EmbeddedSurface.surfaceCoordinateVector point.1 i point.1)
            (EmbeddedSurface.surfaceCoordinateVector point.1 j point.1) := by
    have h := compactSliceSecondFundamentalForm_coordinate surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive point.1 hcoordinate
      (by simpa only [htime] using hleft) (by simpa only [htime] using hright)
      (by simpa only [hnative, htime, hx] using hevolution) i j
    have hroundtrip := chart.chart.left_inv hsource
    change (interiorChart (left := left) (right := right) point.1).chart.symm coordinate = point at hroundtrip
    rw [hroundtrip, hnative] at h
    exact h
  let trivialization := trivializationAt SurfacePoint (SurfaceTangent : S → Type _) point.1
  have htrivialization : point.1 ∈ trivialization.baseSet := mem_baseSet_trivializationAt _ _ _
  let basis : Module.Basis (Fin 2) ℝ (SurfaceTangent point.1) :=
    trivialization.basisAt (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis htrivialization
  have hcoordinates (index : Fin 2) :
      EmbeddedSurface.surfaceCoordinateVector point.1 index point.1 = basis index := by
    rw [EmbeddedSurface.surfaceCoordinateVector_eq_symmL point.1 index
      (mem_chart_source SurfacePoint point.1)]
    simp only [basis, Bundle.Trivialization.basisAt, Module.Basis.map_apply,
      Trivialization.linearEquivAt_symm_apply,
      SurfaceCalculus.direction, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact Trivialization.symmL_apply trivialization htrivialization _
  have hforms :
      (compactSliceSecondFundamentalForm surface data lapse factor coefficient normalCorrection field
        hlapse hfactor hcoefficient hnormalCorrection hfield hpositive point).toLinearMap₁₂ =
        ((-coefficient (point.1, point.2.val) * Real.exp (2 * factor (point.1, point.2.val))) •
          surface.inducedMetric data point.1).toLinearMap₁₂ := by
    apply LinearMap.ext_basis basis basis
    intro i j
    change compactSliceSecondFundamentalForm surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive point (basis i) (basis j) = _
    have h := hentry i j
    rw [hcoordinates i, hcoordinates j] at h
    exact h
  exact congrArg (fun form : SurfaceTangent point.1 →ₗ[ℝ] SurfaceTangent point.1 →ₗ[ℝ] ℝ =>
    form first second) hforms

theorem compactSlice_nullSecondFundamentalForm_zero (time : Set.Icc left right)
    (hleft : left < time.val) (hright : time.val < right) (point : S)
    (hevolution : deriv (fun other => factor (point, other)) time.val =
      -lapse (point, time.val) * coefficient (point, time.val))
    (first second : SurfaceTangent point) :
    compactSliceSecondFundamentalForm surface data lapse factor coefficient normalCorrection field
        hlapse hfactor hcoefficient hnormalCorrection hfield hpositive (point, time) first second +
      (interiorSliceSurface time hleft hright).inducedTensor
        (compactInitialData surface data lapse factor coefficient normalCorrection field
          hlapse hfactor hcoefficient hnormalCorrection hfield hpositive) point first second = 0 := by
  rw [compactSliceSecondFundamentalForm_apply surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive _ hleft hright hevolution,
    interiorSlice_inducedTensor surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive time hleft hright point]
  ring

end

end JSPPenrose.ProductCollar
