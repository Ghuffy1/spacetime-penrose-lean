module

public import JSPPenrose.LocalHalfSpaceSmoothApproximation
public import JSPPenrose.CompactCoordinateCover
public import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! Local ambient C1 extensions for the three-dimensional half-space model. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter Metric Set
open scoped ContDiff Manifold Topology

def splitNormalCoordinate : SpatialPoint ≃L[ℝ] ℝ × (Fin 2 → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).trans
    (Fin.consEquivL ℝ (fun _ : Fin 3 => ℝ)).symm

private theorem splitNormalCoordinate_fst (point : SpatialPoint) :
    (splitNormalCoordinate point).1 = point 0 := rfl

private theorem splitNormalCoordinate_symm_zero (point : ℝ × (Fin 2 → ℝ)) :
    (splitNormalCoordinate.symm point) 0 = point.1 := rfl

theorem exists_coordinate_halfspace_C1_extension
    {function : SpatialPoint → ℝ} {region : Set SpatialPoint} (hregion : IsOpen region)
    (hfunction : ContDiffOn ℝ 1 function (region ∩ range (𝓡∂ 3)))
    {point : SpatialPoint} (hpoint : point ∈ region ∩ range (𝓡∂ 3)) :
    ∃ extension : SpatialPoint → ℝ, ContDiff ℝ 1 extension ∧
      extension =ᶠ[𝓝[range (𝓡∂ 3)] point] function := by
  let coordinates := splitNormalCoordinate
  let transformed := function ∘ coordinates.symm
  let transformedRegion := coordinates.symm ⁻¹' region
  have hopen : IsOpen transformedRegion := hregion.preimage coordinates.symm.continuous
  have hmaps : MapsTo coordinates.symm
      (transformedRegion ∩ {coordinate : ℝ × (Fin 2 → ℝ) | 0 ≤ coordinate.1})
      (region ∩ range (𝓡∂ 3)) := by
    intro coordinate hcoordinate
    refine ⟨hcoordinate.1, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0 ≤ (splitNormalCoordinate.symm coordinate) (0 : SpatialIndex)
    rw [splitNormalCoordinate_symm_zero]
    exact hcoordinate.2
  have htransformed : ContDiffOn ℝ 1 transformed
      (transformedRegion ∩ {coordinate : ℝ × (Fin 2 → ℝ) | 0 ≤ coordinate.1}) :=
    hfunction.comp coordinates.symm.contDiff.contDiffOn hmaps
  have hcenter : coordinates point ∈ transformedRegion := by
    change coordinates.symm (coordinates point) ∈ region
    simpa only [coordinates.symm_apply_apply] using hpoint.1
  obtain ⟨extension, hextension, hequal⟩ := exists_local_halfSpace_C1_extension
    hopen htransformed {coordinates point} isCompact_singleton (singleton_subset_iff.mpr hcenter)
  have hnonnegative : 0 ≤ (coordinates point).1 := by
    have hpointNormal := hpoint.2
    rw [range_modelWithCornersEuclideanHalfSpace] at hpointNormal
    change 0 ≤ point (0 : SpatialIndex) at hpointNormal
    change 0 ≤ (splitNormalCoordinate point).1
    rw [splitNormalCoordinate_fst]
    exact hpointNormal
  have hagree := hequal (coordinates point) ⟨mem_singleton _, hnonnegative⟩
  refine ⟨extension ∘ coordinates, hextension.comp coordinates.contDiff, ?_⟩
  have htendsto : Tendsto coordinates (𝓝[range (𝓡∂ 3)] point)
      (𝓝[{coordinate : ℝ × (Fin 2 → ℝ) | 0 ≤ coordinate.1}] coordinates point) := by
    apply coordinates.continuous.continuousAt.continuousWithinAt.tendsto_nhdsWithin
    intro other hother
    rw [range_modelWithCornersEuclideanHalfSpace] at hother
    change 0 ≤ other (0 : SpatialIndex) at hother
    change 0 ≤ (splitNormalCoordinate other).1
    rw [splitNormalCoordinate_fst]
    exact hother
  filter_upwards [htendsto.eventually hagree] with other hother
  simpa only [Function.comp_apply, transformed, coordinates.symm_apply_apply] using hother

end

end JSPPenrose
