module

public import JSPPenrose.BoundaryChartMap

/-!
An interior restriction of an extended manifold chart has an open Euclidean
target. Both directions retain the smoothness of the original chart.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set Topology
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def interiorEuclideanChart (center : M) : OpenPartialHomeomorph M SpatialPoint where
  toPartialEquiv := ((extChartAt (𝓡∂ 3) center).symm.restr
    (interior (extChartAt (𝓡∂ 3) center).target)).symm
  open_source := by
    change IsOpen ((extChartAt (𝓡∂ 3) center).source ∩
      (extChartAt (𝓡∂ 3) center) ⁻¹' interior (extChartAt (𝓡∂ 3) center).target)
    apply (extendedChart center).continuousOn.isOpen_inter_preimage
    · simpa only [extendedChart, extChartAt_source] using
        (chartAt (EuclideanHalfSpace 3) center).open_source
    · exact isOpen_interior
  open_target := by
    change IsOpen ((extChartAt (𝓡∂ 3) center).target ∩
      interior (extChartAt (𝓡∂ 3) center).target)
    simpa only [inter_eq_right.mpr interior_subset] using
      (isOpen_interior : IsOpen (interior (extChartAt (𝓡∂ 3) center).target))
  continuousOn_toFun := (extendedChart center).continuousOn.mono inter_subset_left
  continuousOn_invFun := (extendedChart center).continuousOn_symm.mono inter_subset_left

theorem interiorEuclideanChart_source (center : M) :
    (interiorEuclideanChart center).source = (extChartAt (𝓡∂ 3) center).source ∩
      (extChartAt (𝓡∂ 3) center) ⁻¹' interior (extChartAt (𝓡∂ 3) center).target := rfl

theorem interiorEuclideanChart_target (center : M) :
    (interiorEuclideanChart center).target = interior (extChartAt (𝓡∂ 3) center).target :=
  inter_eq_right.mpr interior_subset

theorem interiorEuclideanChart_coe (center : M) :
    (interiorEuclideanChart center : M → SpatialPoint) = extChartAt (𝓡∂ 3) center := rfl

theorem interiorEuclideanChart_symm_coe (center : M) :
    ((interiorEuclideanChart center).symm : SpatialPoint → M) =
      (extChartAt (𝓡∂ 3) center).symm := rfl

theorem mem_interiorEuclideanChart_source {center : M} (hcenter : (𝓡∂ 3).IsInteriorPoint center) :
    center ∈ (interiorEuclideanChart center).source :=
  ⟨mem_extChartAt_source center, (𝓡∂ 3).isInteriorPoint_iff.mp hcenter⟩

theorem interiorEuclideanChart_smooth (center : M) :
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞ (interiorEuclideanChart center)
      (interiorEuclideanChart center).source := by
  rw [interiorEuclideanChart_coe, interiorEuclideanChart_source]
  apply (contMDiffOn_extChartAt (I := 𝓡∂ 3) (x := center) (n := ∞)).mono
  intro point hpoint
  simpa only [extChartAt_source] using hpoint.1

theorem interiorEuclideanChart_symm_smooth (center : M) :
    ContMDiffOn 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞ (interiorEuclideanChart center).symm
      (interiorEuclideanChart center).target := by
  rw [interiorEuclideanChart_symm_coe, interiorEuclideanChart_target]
  exact (contMDiffOn_extChartAt_symm (I := 𝓡∂ 3) (n := ∞) center).mono interior_subset

theorem interiorEuclideanChart_mdifferentiable (center : M) :
    (interiorEuclideanChart center).MDifferentiable (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) :=
  ⟨(interiorEuclideanChart_smooth center).mdifferentiableOn (by simp),
    (interiorEuclideanChart_symm_smooth center).mdifferentiableOn (by simp)⟩

end

end JSPPenrose
