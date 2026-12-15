module

public import JSPPenrose.RegularLevelSurface
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.WallExterior

noncomputable section

open Bundle Filter Function Manifold Set
open scoped Classical ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

abbrev Retained (function : M → ℝ) := {point : M // 0 ≤ function point}


/-- The retained side can contain entire components of the original boundary.
At such components the old and new defining functions cut out the same interior. -/
structure Side (function : M → ℝ) : Prop where
  pos : ∀ point : Retained function, 0 < function point.val → (𝓡∂ 3).IsInteriorPoint point.val
  side : ∀ point : Retained function, ¬ (𝓡∂ 3).IsInteriorPoint point.val →
    ∀ᶠ x in 𝓝 point.val, 0 ≤ function x ∧ (0 < function x ↔ (𝓡∂ 3).IsInteriorPoint x)

structure Coordinates (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] where
  chart : PartialEquiv M SpatialPoint
  open_source : IsOpen chart.source
  open_target : IsOpen {y : EuclideanHalfSpace 3 | y.val ∈ chart.target}
  chart_smooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞ chart chart.source
  inverse_smooth : ContMDiffOn 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞ chart.symm chart.target

def Coordinates.full (c : SmoothCoordinateChart M) : Coordinates M where
  chart := c.chart.toPartialEquiv
  open_source := c.chart.open_source
  open_target := c.chart.open_target.preimage continuous_subtype_val
  chart_smooth := c.chart_smooth
  inverse_smooth := c.inverse_smooth

def Coordinates.wall (x : M) (U : Set M) (hU : IsOpen U) : Coordinates M where
  chart := ((chartAt (EuclideanHalfSpace 3) x).restrOpen U hU).extend (𝓡∂ 3)
  open_source := OpenPartialHomeomorph.isOpen_extend_source _
  open_target := by
    let c := (chartAt (EuclideanHalfSpace 3) x).restrOpen U hU
    have heq : {y : EuclideanHalfSpace 3 | y.val ∈ (c.extend (𝓡∂ 3)).target} = c.target := by
      rw [c.extend_target']
      ext y
      change (𝓡∂ 3) y ∈ (𝓡∂ 3) '' c.target ↔ _
      exact (𝓡∂ 3).injective.mem_set_image
    exact heq.symm ▸ c.open_target
  chart_smooth := by
    rw [OpenPartialHomeomorph.extend_source]
    exact ((𝓡∂ 3).contMDiff.comp_contMDiffOn
      (contMDiffOn_chart (I := 𝓡∂ 3) (n := ∞) (x := x))).mono inter_subset_left
  inverse_smooth := by
    let c := (chartAt (EuclideanHalfSpace 3) x).restrOpen U hU
    rw [OpenPartialHomeomorph.extend_target]
    exact (contMDiffOn_chart_symm (I := 𝓡∂ 3) (n := ∞) (x := x)).comp
      ((𝓡∂ 3).contMDiffOn_symm.mono inter_subset_right) (fun _ h => h.1.1)

theorem wall_pos (x y : M) (hy : y ∈ (chartAt (EuclideanHalfSpace 3) x).source) :
    0 < (chartAt (EuclideanHalfSpace 3) x y).val 0 ↔ (𝓡∂ 3).IsInteriorPoint y := by
  let c := chartAt (EuclideanHalfSpace 3) x
  rw [ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ x) hy]
  have hh : 0 < (c y).val 0 ↔ (𝓡∂ 3) (c y) ∈ interior (range (𝓡∂ 3)) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    rfl
  exact hh.trans ⟨c.mem_interior_extend_target (I := 𝓡∂ 3) (c.map_source hy),
    fun h => c.interior_extend_target_subset_interior_range (I := 𝓡∂ 3) h⟩

end
end JSPPenrose.WallExterior
