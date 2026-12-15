module

public import JSPPenrose.CompactCollarInteriorChart
public import JSPPenrose.CoordinateFrame

/-!
The differential of the actual recharted inclusion sends the compact
collar's coordinate vectors to the native time-first collar frame.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
  {left right : ℝ} [hinterval : Fact (left < right)]

local instance compactDifferentialProductChartedSpace :
    ChartedSpace (SurfacePoint × EuclideanHalfSpace 1) (S × Set.Icc left right) :=
  @prodChartedSpace SurfacePoint _ S _ _ (EuclideanHalfSpace 1) _ (Set.Icc left right) _
    (instIccChartedSpace left right)

local instance compactDifferentialProductIsManifold :
    IsManifold intervalProductModel ∞ (S × Set.Icc left right) :=
  IsManifold.prod S (Set.Icc left right)

theorem interiorChart_source (center : S) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold
    (interiorChart (left := left) (right := right) center).chart.source =
      {point | point.1 ∈ (chartAt SurfacePoint center).source ∧
        left < point.2.val ∧ point.2.val < right} := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
  letI : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold
  have hidentity : (compactHalfSpaceDiffeomorph
      (S := S) (left := left) (right := right)).symm.toHomeomorph =
      Homeomorph.refl (S × Set.Icc left right) := by
    apply Homeomorph.ext
    intro point
    have h := (compactHalfSpaceDiffeomorph
      (S := S) (left := left) (right := right)).toHomeomorph.apply_symm_apply point
    change compactHalfSpaceDiffeomorph (S := S) (left := left) (right := right)
      ((compactHalfSpaceDiffeomorph (S := S) (left := left) (right := right)).symm point) = point at h
    rw [compactHalfSpaceDiffeomorph_apply] at h
    exact h
  change (((compactHalfSpaceDiffeomorph (S := S) (left := left) (right := right)).symm).toHomeomorph.toOpenPartialHomeomorph.trans
      (nativeInteriorChart (left := left) (right := right) center)).source = _
  rw [hidentity]
  change ((OpenPartialHomeomorph.refl (S × Set.Icc left right)).trans
    (nativeInteriorChart (left := left) (right := right) center)).source = _
  rw [OpenPartialHomeomorph.refl_trans, nativeInteriorChart_source]

theorem chart_factors_inclusion (center : S) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold
    ((interiorChart (left := left) (right := right) center).chart :
        (S × Set.Icc left right) → SpatialPoint) =
      BoundaryModel.split ∘ coordinateChart center ∘ rechartedInclusion := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
  letI : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold
  funext point
  rfl

theorem inclusion_coordinateVector (center : S) (point : S × Set.Icc left right)
    (hpoint : point.1 ∈ (chartAt SurfacePoint center).source)
    (hleft : left < point.2.val) (hright : point.2.val < right) (index : SpatialIndex) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold
    mfderiv (𝓡∂ 3) model rechartedInclusion point
      ((interiorChart center).coordinateVector index point) =
      coordinateFrame center (rechartedInclusion point) index := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
  letI : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold
  let chart := interiorChart (left := left) (right := right) center
  have hsource : point ∈ chart.chart.source := by
    rw [interiorChart_source]
    exact ⟨hpoint, hleft, hright⟩
  have hnative : (rechartedInclusion point).1 ∈ (chartAt SurfacePoint center).source := hpoint
  have hsplit : MDifferentiableAt 𝓘(ℝ, SurfacePoint × ℝ) 𝓘(ℝ, SpatialPoint)
      BoundaryModel.split (coordinateChart center (rechartedInclusion point)) :=
    (show ContMDiff 𝓘(ℝ, SurfacePoint × ℝ) 𝓘(ℝ, SpatialPoint) ∞ BoundaryModel.split from
      BoundaryModel.split.contDiff.contMDiff).contMDiffAt.mdifferentiableAt (by simp)
  have hcoordinate := (coordinateChart_smoothAt center hnative).mdifferentiableAt (by simp)
  have hinclusion := (rechartedInclusion_smooth point).mdifferentiableAt (by simp)
  have hfactor : mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart point =
      BoundaryModel.split.toContinuousLinearMap.comp
        ((mfderiv model 𝓘(ℝ, SurfacePoint × ℝ) (coordinateChart center) (rechartedInclusion point)).comp
          (mfderiv (𝓡∂ 3) model rechartedInclusion point)) := by
    rw [chart_factors_inclusion, mfderiv_comp point hsplit (hcoordinate.comp point hinclusion),
      mfderiv_comp point hcoordinate hinclusion, mfderiv_eq_fderiv, BoundaryModel.split.fderiv]
    apply ContinuousLinearMap.ext
    intro vector
    rfl
  have hrightVector :
      mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart point (chart.coordinateVector index point) =
        spatialDirection index := by
    change mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart point
      ((mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart point).inverse (spatialDirection index)) = _
    exact (chart.chartDifferential_isInvertible hsource).self_apply_inverse _
  apply (coordinateChart_differential_isInvertible center hnative).injective
  apply BoundaryModel.split.injective
  change BoundaryModel.split
    (mfderiv model 𝓘(ℝ, SurfacePoint × ℝ) (coordinateChart center) (rechartedInclusion point)
      (mfderiv (𝓡∂ 3) model rechartedInclusion point (chart.coordinateVector index point))) = _
  have hright := coordinateFrame_chart_differential center hnative index
  rw [hright, BoundaryModel.split.apply_symm_apply]
  rw [hfactor] at hrightVector
  exact hrightVector

end

end JSPPenrose.ProductCollar
