module

public import JSPPenrose.ProductCollarConnection
public import JSPPenrose.SurfaceCoordinateFrame
public import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
Actual coordinate tangent fields on the natural collar product and their
commutation relations. The chart is the surface chart times the identity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

def coordinateChart (center : S) : S × ℝ → SurfacePoint × ℝ :=
  Prod.map (chartAt SurfacePoint center) id

theorem coordinateChart_smoothAt (center : S) {point : S × ℝ}
    (hpoint : point.1 ∈ (chartAt SurfacePoint center).source) :
    ContMDiffAt model 𝓘(ℝ, SurfacePoint × ℝ) ∞ (coordinateChart center) point := by
  have hchart := (contMDiffOn_chart (I := 𝓡 2) (x := center) (n := ∞)).contMDiffAt
    ((chartAt SurfacePoint center).open_source.mem_nhds hpoint)
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  simpa only [coordinateChart] using
    (hchart.prodMap' (contMDiffAt_id (I := 𝓘(ℝ, ℝ))))

theorem coordinateChart_differential (center : S) {point : S × ℝ}
    (hpoint : point.1 ∈ (chartAt SurfacePoint center).source) :
    mfderiv model 𝓘(ℝ, SurfacePoint × ℝ) (coordinateChart center) point =
      (mfderiv (𝓡 2) 𝓘(ℝ, SurfacePoint) (chartAt SurfacePoint center) point.1).prodMap
        (ContinuousLinearMap.id ℝ ℝ) := by
  have hchart : MDifferentiableAt (𝓡 2) 𝓘(ℝ, SurfacePoint)
      (chartAt SurfacePoint center) point.1 :=
    ((contMDiffOn_chart (I := 𝓡 2) (x := center) (n := ∞)).contMDiffAt
      ((chartAt SurfacePoint center).open_source.mem_nhds hpoint)).mdifferentiableAt (by simp)
  apply ContinuousLinearMap.ext
  intro vector
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  have h := congrArg (fun derivative => derivative vector)
    (mfderiv_prodMap (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ))
      (J := 𝓘(ℝ, SurfacePoint)) (J' := 𝓘(ℝ, ℝ))
      hchart (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ))))
  rw [mfderiv_id] at h
  convert h using 1 <;> rfl

theorem coordinateChart_differential_isInvertible (center : S) {point : S × ℝ}
    (hpoint : point.1 ∈ (chartAt SurfacePoint center).source) :
    (mfderiv model 𝓘(ℝ, SurfacePoint × ℝ) (coordinateChart center) point).IsInvertible := by
  rw [coordinateChart_differential center hpoint]
  obtain ⟨equivalence, hequivalence⟩ := EmbeddedSurface.surfaceChartDifferential_isInvertible center hpoint
  refine ⟨equivalence.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ), ?_⟩
  rw [ContinuousLinearEquiv.coe_prodCongr, hequivalence, ContinuousLinearEquiv.coe_refl]

def constantCoordinateField (vector : SurfacePoint × ℝ) (point : SurfacePoint × ℝ) :
    TangentSpace 𝓘(ℝ, SurfacePoint × ℝ) point := vector

theorem constantCoordinateField_smooth (vector : SurfacePoint × ℝ) :
    ContMDiff 𝓘(ℝ, SurfacePoint × ℝ) 𝓘(ℝ, SurfacePoint × ℝ).tangent ∞
      (fun point => TotalSpace.mk' (SurfacePoint × ℝ) point (constantCoordinateField vector point)) := by
  exact contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const

theorem coordinateChart_pullback_timeField (center : S) {point : S × ℝ}
    (hpoint : point.1 ∈ (chartAt SurfacePoint center).source) :
    VectorField.mpullback model 𝓘(ℝ, SurfacePoint × ℝ) (coordinateChart center)
      (constantCoordinateField (0, 1)) point = timeField point := by
  apply (coordinateChart_differential_isInvertible center hpoint).inverse_apply_eq.mpr
  rw [coordinateChart_differential center hpoint]
  change ((0 : SurfacePoint), (1 : ℝ)) =
    ((mfderiv (𝓡 2) 𝓘(ℝ, SurfacePoint) (chartAt SurfacePoint center) point.1) 0, 1)
  rw [map_zero]

theorem coordinateChart_pullback_leafVector (center : S) (index : Fin 2) {point : S × ℝ}
    (hpoint : point.1 ∈ (chartAt SurfacePoint center).source) :
    VectorField.mpullback model 𝓘(ℝ, SurfacePoint × ℝ) (coordinateChart center)
      (constantCoordinateField (SurfaceCalculus.direction index, 0)) point =
      leafLift (EmbeddedSurface.surfaceCoordinateVector center index) point := by
  apply (coordinateChart_differential_isInvertible center hpoint).inverse_apply_eq.mpr
  rw [coordinateChart_differential center hpoint]
  change (SurfaceCalculus.direction index, (0 : ℝ)) =
    ((mfderiv (𝓡 2) 𝓘(ℝ, SurfacePoint) (chartAt SurfacePoint center) point.1)
      ((mfderiv (𝓡 2) 𝓘(ℝ, SurfacePoint) (chartAt SurfacePoint center) point.1).inverse
        (SurfaceCalculus.direction index)), 0)
  rw [(EmbeddedSurface.surfaceChartDifferential_isInvertible center hpoint).self_apply_inverse]

theorem constantCoordinateField_commute (first second : SurfacePoint × ℝ) :
    VectorField.mlieBracket 𝓘(ℝ, SurfacePoint × ℝ)
      (constantCoordinateField first) (constantCoordinateField second) = 0 := by
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  change VectorField.lieBracketWithin ℝ (fun _ : SurfacePoint × ℝ => first)
    (fun _ : SurfacePoint × ℝ => second) Set.univ = 0
  rw [VectorField.lieBracketWithin_eq]
  funext point
  simp

theorem pulledCoordinateFields_commute (center : S) {point : S × ℝ}
    (hpoint : point.1 ∈ (chartAt SurfacePoint center).source) (first second : SurfacePoint × ℝ) :
    VectorField.mlieBracket model
      (VectorField.mpullback model 𝓘(ℝ, SurfacePoint × ℝ) (coordinateChart center)
        (constantCoordinateField first))
      (VectorField.mpullback model 𝓘(ℝ, SurfacePoint × ℝ) (coordinateChart center)
        (constantCoordinateField second)) point = 0 := by
  letI : IsManifold model (minSmoothness ℝ 2) (S × ℝ) := by
    simpa using (inferInstance : IsManifold model 2 (S × ℝ))
  have h := VectorField.mpullback_mlieBracket (I := model) (I' := 𝓘(ℝ, SurfacePoint × ℝ))
    (f := coordinateChart center)
    (V := constantCoordinateField first) (W := constantCoordinateField second)
    ((constantCoordinateField_smooth first _).mdifferentiableAt (by simp))
    ((constantCoordinateField_smooth second _).mdifferentiableAt (by simp))
    (coordinateChart_smoothAt center hpoint) (by simp)
  simpa only [constantCoordinateField_commute, VectorField.mpullback_zero, Pi.zero_apply] using h.symm

theorem time_leafCoordinate_commute (center : S) (index : Fin 2) {point : S × ℝ}
    (hpoint : point.1 ∈ (chartAt SurfacePoint center).source) :
    VectorField.mlieBracket model timeField
      (leafLift (EmbeddedSurface.surfaceCoordinateVector center index)) point = 0 := by
  have htime : timeField =ᶠ[𝓝 point]
      VectorField.mpullback model 𝓘(ℝ, SurfacePoint × ℝ) (coordinateChart center)
        (constantCoordinateField (0, 1)) := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      ((chartAt SurfacePoint center).open_source.mem_nhds hpoint)] with other hother
    exact (coordinateChart_pullback_timeField center hother).symm
  have hleaf : leafLift (EmbeddedSurface.surfaceCoordinateVector center index) =ᶠ[𝓝 point]
      VectorField.mpullback model 𝓘(ℝ, SurfacePoint × ℝ) (coordinateChart center)
        (constantCoordinateField (SurfaceCalculus.direction index, 0)) := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      ((chartAt SurfacePoint center).open_source.mem_nhds hpoint)] with other hother
    exact (coordinateChart_pullback_leafVector center index hother).symm
  rw [htime.mlieBracket_vectorField_eq hleaf]
  exact pulledCoordinateFields_commute center hpoint (0, 1) (SurfaceCalculus.direction index, 0)

theorem leafCoordinates_commute (center : S) (first second : Fin 2) {point : S × ℝ}
    (hpoint : point.1 ∈ (chartAt SurfacePoint center).source) :
    VectorField.mlieBracket model
      (leafLift (EmbeddedSurface.surfaceCoordinateVector center first))
      (leafLift (EmbeddedSurface.surfaceCoordinateVector center second)) point = 0 := by
  have hfirst : leafLift (EmbeddedSurface.surfaceCoordinateVector center first) =ᶠ[𝓝 point]
      VectorField.mpullback model 𝓘(ℝ, SurfacePoint × ℝ) (coordinateChart center)
        (constantCoordinateField (SurfaceCalculus.direction first, 0)) := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      ((chartAt SurfacePoint center).open_source.mem_nhds hpoint)] with other hother
    exact (coordinateChart_pullback_leafVector center first hother).symm
  have hsecond : leafLift (EmbeddedSurface.surfaceCoordinateVector center second) =ᶠ[𝓝 point]
      VectorField.mpullback model 𝓘(ℝ, SurfacePoint × ℝ) (coordinateChart center)
        (constantCoordinateField (SurfaceCalculus.direction second, 0)) := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      ((chartAt SurfacePoint center).open_source.mem_nhds hpoint)] with other hother
    exact (coordinateChart_pullback_leafVector center second hother).symm
  rw [hfirst.mlieBracket_vectorField_eq hsecond]
  exact pulledCoordinateFields_commute center hpoint
    (SurfaceCalculus.direction first, 0) (SurfaceCalculus.direction second, 0)

end

end JSPPenrose.ProductCollar
