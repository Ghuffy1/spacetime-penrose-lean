module

public import JSPPenrose.CompatibleRechartDiffeomorph
public import JSPPenrose.CompactProductCollarMetric
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
The actual three-dimensional half-space atlas and identity diffeomorphism
for the product of a closed surface with a compact interval.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

local instance compactRechartProductChartedSpace {left right : ℝ} [Fact (left < right)] :
    ChartedSpace (SurfacePoint × EuclideanHalfSpace 1) (S × Set.Icc left right) :=
  @prodChartedSpace SurfacePoint _ S _ _ (EuclideanHalfSpace 1) _ (Set.Icc left right) _
    (instIccChartedSpace left right)

local instance compactRechartProductIsManifold {left right : ℝ} [Fact (left < right)] :
    IsManifold intervalProductModel ∞ (S × Set.Icc left right) :=
  IsManifold.prod S (Set.Icc left right)

def compactHalfSpaceAtlas {left right : ℝ} [Fact (left < right)] :
    ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) :=
  CompatibleModelRechart.chartedSpace halfSpaceHomeomorph (S × Set.Icc left right)

theorem compactHalfSpace_isManifold {left right : ℝ} [Fact (left < right)] :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
    IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := by
  letI : IsManifold halfSpaceProductModel ∞ (S × Set.Icc left right) := by
    change IsManifold (intervalProductModel.transContinuousLinearEquiv halfSpaceAmbientEquiv) ∞
      (S × Set.Icc left right)
    infer_instance
  exact CompatibleModelRechart.isManifold (N := S × Set.Icc left right)
    (I := halfSpaceProductModel) (J := 𝓡∂ 3)
    halfSpaceHomeomorph (fun point => rfl) ∞

def compactHalfSpaceDiffeomorph {left right : ℝ} [Fact (left < right)] :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
    (S × Set.Icc left right) ≃ₘ⟮intervalProductModel, 𝓡∂ 3⟯ (S × Set.Icc left right) := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
  exact (ContinuousLinearEquiv.toTransContinuousLinearEquiv intervalProductModel
    (S × Set.Icc left right) halfSpaceAmbientEquiv).trans
      (CompatibleModelRechart.identityDiffeomorph (I := halfSpaceProductModel) (J := 𝓡∂ 3)
        halfSpaceHomeomorph (fun point => rfl) ∞)

theorem compactHalfSpaceDiffeomorph_apply {left right : ℝ} [Fact (left < right)]
    (point : S × Set.Icc left right) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
    compactHalfSpaceDiffeomorph point = point := rfl

theorem compactHalfSpace_boundary_compact [CompactSpace S] {left right : ℝ} [Fact (left < right)] :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
    IsCompact ((𝓡∂ 3).boundary (S × Set.Icc left right)) := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
  letI : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold
  exact ((𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)).isCompact

end

end JSPPenrose.ProductCollar
