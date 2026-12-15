module

public import JSPPenrose.BoundaryNormal
public import JSPPenrose.IntrinsicVolume
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
A globally smooth ambient extension of the canonical inward boundary normal.
Local chart extensions are glued by the vector-bundle partition-of-unity theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

theorem exists_global_boundaryNormal_extension (data : SmoothInitialData M)
    (endChart : AsymptoticEnd M) :
    ∃ vector : SpatialVectorField M,
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun point => TotalSpace.mk' SpatialPoint point (vector point)) ∧
      ∀ point : BoundaryPoint M, vector point.val = data.boundaryUnitNormal.value point := by
  classical
  let : SigmaCompactSpace M := endChart.sigmaCompactSpace
  let admissible : ∀ point : M, Set (SpatialTangent point) := fun point =>
    if hboundary : (𝓡∂ 3).IsBoundaryPoint point then
      {data.boundaryUnitNormal.value ⟨point, hboundary⟩} else univ
  have hconvex : ∀ point, Convex ℝ (admissible point) := by
    intro point
    dsimp [admissible]
    split_ifs
    · exact convex_singleton _
    · exact convex_univ
  have hlocal : ∀ point : M, ∃ neighborhood ∈ 𝓝 point, ∃ vector : SpatialVectorField M,
      ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun x => TotalSpace.mk' SpatialPoint x (vector x)) neighborhood ∧
      ∀ x ∈ neighborhood, vector x ∈ admissible x := by
    intro point
    by_cases hboundary : (𝓡∂ 3).IsBoundaryPoint point
    · let center : BoundaryPoint M := ⟨point, hboundary⟩
      refine ⟨(chartAt (EuclideanHalfSpace 3) point).source,
        (chartAt (EuclideanHalfSpace 3) point).open_source.mem_nhds
          (mem_chart_source (EuclideanHalfSpace 3) point),
        data.boundaryNormalExtension center, ?_, ?_⟩
      · intro x hx
        exact (data.boundaryNormalExtension_smoothAt center hx).contMDiffWithinAt
      · intro x hx
        dsimp [admissible]
        split_ifs with hboundaryX
        · exact (data.boundaryUnitNormal_eq_extension center ⟨x, hboundaryX⟩ hx).symm
        · trivial
    · refine ⟨(𝓡∂ 3).interior M,
        ((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)).mem_nhds
          (((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint point).mpr hboundary),
        (fun _ => 0), ?_, ?_⟩
      · exact contMDiffOn_zeroSection ℝ (SpatialTangent : M → Type _)
      · intro x hx
        have hnot := ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).mp hx
        simp only [admissible, dite_eq_right hnot, mem_univ]
  obtain ⟨extensionSection, hsection⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (𝓡∂ 3) (SpatialTangent : M → Type _) admissible hconvex hlocal
  refine ⟨fun point => extensionSection point, extensionSection.contMDiff, ?_⟩
  intro point
  have hvalue := hsection point.val
  dsimp only [admissible] at hvalue
  split_ifs at hvalue with hboundary
  · exact hvalue
  · exact False.elim (hboundary point.property)

theorem exists_compact_boundaryNormal_extension (data : SmoothInitialData M)
    (endChart : AsymptoticEnd M) :
    ∃ vector : SpatialVectorField M,
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun point => TotalSpace.mk' SpatialPoint point (vector point)) ∧
      IsCompact (closure {point : M | vector point ≠ 0}) ∧
      ∀ point : BoundaryPoint M, vector point.val = data.boundaryUnitNormal.value point := by
  let : SigmaCompactSpace M := endChart.sigmaCompactSpace
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨vector, hsmooth, hboundary⟩ := data.exists_global_boundaryNormal_extension endChart
  obtain ⟨container, hcompact, hinside, _⟩ :=
    exists_compact_between data.compact_boundary isOpen_univ (subset_univ _)
  obtain ⟨cutoff, hone, hzero, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡∂ 3) ((𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)) hinside (n := (⊤ : ℕ∞))
  let extension : SpatialVectorField M := fun point => cutoff point • vector point
  refine ⟨extension, cutoff.contMDiff.smul_section hsmooth, ?_, ?_⟩
  · apply hcompact.of_isClosed_subset isClosed_closure
    apply hcompact.isClosed.closure_subset_iff.mpr
    intro point hpoint
    by_contra houtside
    exact hpoint (by simp only [extension, hzero point houtside, zero_smul])
  · intro point
    have hcutoff : cutoff point.val = 1 := hone.self_of_nhdsSet point.val point.property
    change cutoff point.val • vector point.val = data.boundaryUnitNormal.value point
    rw [hcutoff, one_smul, hboundary point]

end

end JSPPenrose.SmoothInitialData
