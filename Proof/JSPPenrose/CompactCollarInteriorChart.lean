module

public import JSPPenrose.IntervalInteriorChart
public import JSPPenrose.CompactCollarInitialData
public import JSPPenrose.ProductCollarCoordinateForms

/-!
Actual interior Euclidean charts of the recharted compact collar, with
the time coordinate placed first.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
  {left right : ℝ} [hinterval : Fact (left < right)]

local instance compactInteriorProductChartedSpace :
    ChartedSpace (SurfacePoint × EuclideanHalfSpace 1) (S × Set.Icc left right) :=
  @prodChartedSpace SurfacePoint _ S _ _ (EuclideanHalfSpace 1) _ (Set.Icc left right) _
    (instIccChartedSpace left right)

local instance compactInteriorProductIsManifold :
    IsManifold intervalProductModel ∞ (S × Set.Icc left right) :=
  IsManifold.prod S (Set.Icc left right)

def nativeInteriorChart (center : S) : OpenPartialHomeomorph (S × Set.Icc left right) SpatialPoint :=
  ((chartAt SurfacePoint center).prod intervalInteriorChart).trans
    BoundaryModel.split.toHomeomorph.toOpenPartialHomeomorph

theorem nativeInteriorChart_source (center : S) :
    (nativeInteriorChart (left := left) (right := right) center).source =
      {point | point.1 ∈ (chartAt SurfacePoint center).source ∧
        left < point.2.val ∧ point.2.val < right} := by
  ext point
  simp [nativeInteriorChart, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.prod_source, intervalInteriorChart]

theorem nativeInteriorChart_target (center : S) :
    (nativeInteriorChart (left := left) (right := right) center).target =
      {coordinate | BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target ∧
        left < coordinate 0 ∧ coordinate 0 < right} := by
  ext coordinate
  simp [nativeInteriorChart, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.prod_target, intervalInteriorChart, BoundaryModel.projection,
    BoundaryModel.split, BoundaryModel.splitLinearEquiv]

theorem nativeInteriorChart_smooth (center : S) :
    ContMDiffOn intervalProductModel 𝓘(ℝ, SpatialPoint) ∞
      (nativeInteriorChart (left := left) (right := right) center) (nativeInteriorChart center).source := by
  have hproduct := (contMDiffOn_chart (I := 𝓡 2) (x := center) (n := ∞)).prodMap
    (intervalInteriorChart_smooth (left := left) (right := right))
  intro point hpoint
  have hsource : point ∈ (chartAt SurfacePoint center).source ×ˢ
      (intervalInteriorChart (left := left) (right := right)).source := by
    simpa only [nativeInteriorChart, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ,
      OpenPartialHomeomorph.prod_source] using hpoint
  have hinner := hproduct point hsource
  have hlinear : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, SpatialPoint) ∞
      BoundaryModel.split
      ((chartAt SurfacePoint center) point.1,
        (intervalInteriorChart (left := left) (right := right)) point.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact BoundaryModel.split.contDiff.contMDiff.contMDiffAt
  have hsplit : (BoundaryModel.split.toHomeomorph : SurfacePoint × ℝ → SpatialPoint) =
      (BoundaryModel.split : SurfacePoint × ℝ → SpatialPoint) := rfl
  have hcomposed := hlinear.comp_contMDiffWithinAt point hinner
  simp +instances only [intervalProductModel, compactInteriorProductChartedSpace,
    ModelProd, instTopologicalSpaceModelProd, hsplit,
    nativeInteriorChart, OpenPartialHomeomorph.coe_trans,
    Homeomorph.toOpenPartialHomeomorph_apply, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ,
    OpenPartialHomeomorph.prod_source, OpenPartialHomeomorph.prod_apply,
    Function.comp_def, Prod.map_apply] at hcomposed ⊢
  convert hcomposed using 1 <;> rfl

theorem nativeInteriorChart_inverse_smooth (center : S) :
    ContMDiffOn 𝓘(ℝ, SpatialPoint) intervalProductModel ∞
      (nativeInteriorChart (left := left) (right := right) center).symm
      (nativeInteriorChart (left := left) (right := right) center).target := by
  have hproduct := (contMDiffOn_chart_symm (I := 𝓡 2) (x := center) (n := ∞)).prodMap
    (intervalInteriorChart_inverse_smooth (left := left) (right := right))
  have hlinear : ContMDiffOn 𝓘(ℝ, SpatialPoint) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      BoundaryModel.split.symm
      (nativeInteriorChart (left := left) (right := right) center).target := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact BoundaryModel.split.symm.contDiff.contMDiff.contMDiffOn
  have hsplitInverse :
      (BoundaryModel.split.toHomeomorph.symm : SpatialPoint → SurfacePoint × ℝ) =
        (BoundaryModel.split.symm : SpatialPoint → SurfacePoint × ℝ) := rfl
  intro coordinate hcoordinate
  have h := hproduct.comp hlinear
    (s := (nativeInteriorChart (left := left) (right := right) center).target)
    (fun _ hmem => by
      simpa +instances only [hsplitInverse, ModelProd, instTopologicalSpaceModelProd,
        nativeInteriorChart, OpenPartialHomeomorph.trans_target,
        Homeomorph.toOpenPartialHomeomorph_target, mem_inter_iff, mem_univ, true_and,
        mem_preimage, Homeomorph.toOpenPartialHomeomorph_symm_apply,
        OpenPartialHomeomorph.prod_target] using hmem)
  have hcomposed := h coordinate hcoordinate
  simp +instances only [intervalProductModel, compactInteriorProductChartedSpace,
    ModelProd, instTopologicalSpaceModelProd, hsplitInverse,
    nativeInteriorChart, OpenPartialHomeomorph.coe_trans_symm,
    Homeomorph.toOpenPartialHomeomorph_symm_apply, OpenPartialHomeomorph.prod_symm_apply,
    Function.comp_def, Prod.map_apply] at hcomposed ⊢
  convert hcomposed using 1 <;> rfl

def interiorChart (center : S) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold
    SmoothCoordinateChart (S × Set.Icc left right) := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
  letI : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold
  have hmap :
      (compactHalfSpaceDiffeomorph.symm.toHomeomorph.toOpenPartialHomeomorph :
        S × Set.Icc left right → S × Set.Icc left right) =
        (compactHalfSpaceDiffeomorph.symm : S × Set.Icc left right → S × Set.Icc left right) := rfl
  have hmapInverse :
      (compactHalfSpaceDiffeomorph.symm.toHomeomorph.toOpenPartialHomeomorph.symm :
        S × Set.Icc left right → S × Set.Icc left right) =
        (compactHalfSpaceDiffeomorph : S × Set.Icc left right → S × Set.Icc left right) := rfl
  refine {
    chart := compactHalfSpaceDiffeomorph.symm.toHomeomorph.toOpenPartialHomeomorph.trans
      (nativeInteriorChart center)
    chart_smooth := ?_
    inverse_smooth := ?_
  }
  · simpa only [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, univ_inter, hmap, Diffeomorph.coe_toHomeomorph]
      using (nativeInteriorChart_smooth center).comp
        (compactHalfSpaceDiffeomorph.symm.contMDiff.contMDiffOn
          (s := compactHalfSpaceDiffeomorph.symm ⁻¹' (nativeInteriorChart center).source))
        (fun _ h => h)
  · have h := (compactHalfSpaceDiffeomorph
        (S := S) (left := left) (right := right)).contMDiff.comp_contMDiffOn
      (nativeInteriorChart_inverse_smooth (left := left) (right := right) center)
    simpa only [OpenPartialHomeomorph.coe_trans_symm, OpenPartialHomeomorph.trans_target,
      Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_target,
      preimage_univ, inter_univ, Diffeomorph.coe_toHomeomorph_symm,
      hmapInverse] using h

end

end JSPPenrose.ProductCollar
