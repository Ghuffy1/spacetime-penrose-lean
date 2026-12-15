module

public import JSPPenrose.SurfaceScalarCalculus
public import JSPPenrose.EmbeddedSurfaceCoordinateDensity
public import JSPPenrose.SurfaceCoordinateLaplacian
public import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
Actual surface coordinate frames and their action on scalar functions.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle FiberBundle Filter Manifold Matrix Module Set
open scoped BigOperators ContDiff Manifold Topology Matrix.Norms.Elementwise

def constantSurfaceVector (vector : SurfacePoint) (point : SurfacePoint) :
    TangentSpace 𝓘(ℝ, SurfacePoint) point := vector

private theorem constantSurfaceVector_smooth (vector : SurfacePoint) :
    ContMDiff 𝓘(ℝ, SurfacePoint) 𝓘(ℝ, SurfacePoint).tangent ∞
      (fun point : SurfacePoint => TotalSpace.mk' SurfacePoint
        (E := TangentSpace 𝓘(ℝ, SurfacePoint)) point (constantSurfaceVector vector point)) := by
  apply contMDiff_vectorSpace_iff_contDiff.mpr
  exact contDiff_const

namespace EmbeddedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem surfaceChart_target_eq (center : S) :
    (extChartAt (𝓡 2) center).target = (chartAt SurfacePoint center).target := by
  simp only [extChartAt_target, modelWithCornersSelf_coe_symm,
    (𝓡 2).range_eq_univ, preimage_id, inter_univ]

def surfaceCoordinateVector (center : S) (index : Fin 2) : SurfaceVectorField S :=
  VectorField.mpullback (𝓡 2) 𝓘(ℝ, SurfacePoint) (chartAt SurfacePoint center)
    (constantSurfaceVector (SurfaceCalculus.direction index))

theorem surfaceChartDifferential_isInvertible (center : S) {point : S}
    (hpoint : point ∈ (chartAt SurfacePoint center).source) :
    (mfderiv (𝓡 2) 𝓘(ℝ, SurfacePoint) (chartAt SurfacePoint center) point).IsInvertible :=
  ⟨(mdifferentiable_chart (I := 𝓡 2) center).mfderiv hpoint, rfl⟩

theorem surfaceCoordinateVector_smoothAt (center : S) (index : Fin 2) {point : S}
    (hpoint : point ∈ (chartAt SurfacePoint center).source) :
    ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (surfaceCoordinateVector center index x)) point := by
  exact (constantSurfaceVector_smooth (SurfaceCalculus.direction index)
    ((chartAt SurfacePoint center) point)).mpullback_vectorField_preimage (n := ∞)
    ((contMDiffOn_chart (I := 𝓡 2) (x := center) (n := ∞)).contMDiffAt
      ((chartAt SurfacePoint center).open_source.mem_nhds hpoint))
    (surfaceChartDifferential_isInvertible center hpoint) (by simp)

theorem surfaceCoordinateVector_in_chart (center : S) (index : Fin 2)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    surfaceCoordinateVector center index ((chartAt SurfacePoint center).symm coordinate) =
      chartInverseDifferential center coordinate (SurfaceCalculus.direction index) := by
  change (mfderiv (𝓡 2) 𝓘(ℝ, SurfacePoint) (chartAt SurfacePoint center)
    ((chartAt SurfacePoint center).symm coordinate)).inverse
      (SurfaceCalculus.direction index) = _
  apply (surfaceChartDifferential_isInvertible center
    ((chartAt SurfacePoint center).map_target hcoordinate)).inverse_apply_eq.mpr
  exact (congrArg (fun derivative => derivative (SurfaceCalculus.direction index))
    ((mdifferentiable_chart (I := 𝓡 2) center).comp_symm_deriv hcoordinate)).symm

theorem surfaceCoordinateVector_eq_symmL (center : S) (index : Fin 2) {point : S}
    (hpoint : point ∈ (chartAt SurfacePoint center).source) :
    surfaceCoordinateVector center index point =
      (trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).symmL ℝ point
        (SurfaceCalculus.direction index) := by
  change (mfderiv (𝓡 2) 𝓘(ℝ, SurfacePoint) (chartAt SurfacePoint center) point).inverse
    (SurfaceCalculus.direction index) = _
  apply (surfaceChartDifferential_isInvertible center hpoint).inverse_apply_eq.mpr
  have hchart :
      mfderiv (𝓡 2) 𝓘(ℝ, SurfacePoint) (chartAt SurfacePoint center) point =
        (trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).continuousLinearMapAt
          ℝ point := by
    simpa only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] using
      (TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 2) hpoint).symm
  rw [hchart]
  exact (Trivialization.continuousLinearMapAt_symmL
    (trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center)
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hpoint)
    (SurfaceCalculus.direction index)).symm

def surfaceCoordinateBasis (center : S) {coordinate : SurfacePoint}
    (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    Basis (Fin 2) ℝ (SurfaceTangent ((chartAt SurfacePoint center).symm coordinate)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map
    (((mdifferentiable_chart (I := 𝓡 2) center).symm.mfderiv
      (by simpa only [OpenPartialHomeomorph.symm_source] using hcoordinate)).toLinearEquiv)

theorem surfaceCoordinateBasis_apply (center : S) {coordinate : SurfacePoint}
    (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) (index : Fin 2) :
    surfaceCoordinateBasis center hcoordinate index =
      chartInverseDifferential center coordinate (SurfaceCalculus.direction index) := by
  rw [surfaceCoordinateBasis, Module.Basis.map_apply]
  change chartInverseDifferential center coordinate
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis index) = _
  simp [SurfaceCalculus.direction, EuclideanSpace.basisFun_apply]

theorem surfaceCoordinateVector_eq_basis (center : S) {coordinate : SurfacePoint}
    (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) (index : Fin 2) :
    surfaceCoordinateVector center index ((chartAt SurfacePoint center).symm coordinate) =
      surfaceCoordinateBasis center hcoordinate index := by
  rw [surfaceCoordinateVector_in_chart center index hcoordinate,
    surfaceCoordinateBasis_apply center hcoordinate index]

theorem surfaceCoordinateVector_commute (center : S) (first second : Fin 2) {point : S}
    (hpoint : point ∈ (chartAt SurfacePoint center).source) :
    VectorField.mlieBracket (𝓡 2) (surfaceCoordinateVector center first)
      (surfaceCoordinateVector center second) point = 0 := by
  letI : IsManifold (𝓡 2) (minSmoothness ℝ 2) S := by
    simpa using (inferInstance : IsManifold (𝓡 2) 2 S)
  have h := VectorField.mpullback_mlieBracket (I := 𝓡 2) (I' := 𝓘(ℝ, SurfacePoint))
    (f := chartAt SurfacePoint center) (n := ∞)
    (V := constantSurfaceVector (SurfaceCalculus.direction first))
    (W := constantSurfaceVector (SurfaceCalculus.direction second))
    ((constantSurfaceVector_smooth (SurfaceCalculus.direction first)
      ((chartAt SurfacePoint center) point)).mdifferentiableAt (by simp))
    ((constantSurfaceVector_smooth (SurfaceCalculus.direction second)
      ((chartAt SurfacePoint center) point)).mdifferentiableAt (by simp))
    ((contMDiffOn_chart (I := 𝓡 2) (x := center) (n := ∞)).contMDiffAt
      ((chartAt SurfacePoint center).open_source.mem_nhds hpoint)) (by simp)
  have hzero : VectorField.mlieBracket 𝓘(ℝ, SurfacePoint)
      (constantSurfaceVector (SurfaceCalculus.direction first))
      (constantSurfaceVector (SurfaceCalculus.direction second)) = 0 := by
    rw [← VectorField.mlieBracketWithin_univ,
      VectorField.mlieBracketWithin_eq_lieBracketWithin]
    change VectorField.lieBracketWithin ℝ (fun _ : SurfacePoint => SurfaceCalculus.direction first)
      (fun _ : SurfacePoint => SurfaceCalculus.direction second) Set.univ = 0
    rw [VectorField.lieBracketWithin_eq]
    funext x
    simp
  simpa only [hzero, VectorField.mpullback_zero, Pi.zero_apply, surfaceCoordinateVector] using h.symm

theorem surfaceCoordinateVector_derivative (center : S) (index : Fin 2)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target)
    {function : S → ℝ}
    (hfunction : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) function
      ((chartAt SurfacePoint center).symm coordinate)) :
    mvfderiv (I := 𝓡 2) function ((chartAt SurfacePoint center).symm coordinate)
      (surfaceCoordinateVector center index ((chartAt SurfacePoint center).symm coordinate)) =
      SurfaceCalculus.partialDerivative index (function ∘ (chartAt SurfacePoint center).symm)
        coordinate := by
  rw [surfaceCoordinateVector_in_chart center index hcoordinate]
  have h := mvfderiv_comp_apply coordinate hfunction
    ((mdifferentiable_chart (I := 𝓡 2) center).mdifferentiableAt_symm hcoordinate)
    (SurfaceCalculus.direction index)
  rw [mvfderiv_eq_fderiv] at h
  change SurfaceCalculus.partialDerivative index (function ∘ (chartAt SurfacePoint center).symm)
      coordinate =
    mvfderiv (I := 𝓡 2) function ((chartAt SurfacePoint center).symm coordinate)
      (chartInverseDifferential center coordinate (SurfaceCalculus.direction index)) at h
  exact h.symm

theorem surfaceCoordinateVector_derivative_of_eq (center : S) (index : Fin 2)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target)
    {function : S → ℝ} {coordinateFunction : SurfacePoint → ℝ}
    (hfunction : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) function
      ((chartAt SurfacePoint center).symm coordinate))
    (hvalue : ∀ x ∈ (chartAt SurfacePoint center).target,
      function ((chartAt SurfacePoint center).symm x) = coordinateFunction x) :
    mvfderiv (I := 𝓡 2) function ((chartAt SurfacePoint center).symm coordinate)
      (surfaceCoordinateVector center index ((chartAt SurfacePoint center).symm coordinate)) =
      SurfaceCalculus.partialDerivative index coordinateFunction coordinate := by
  rw [surfaceCoordinateVector_derivative center index hcoordinate hfunction]
  have hlocal : (function ∘ (chartAt SurfacePoint center).symm) =ᶠ[𝓝 coordinate]
      coordinateFunction := by
    filter_upwards [(chartAt SurfacePoint center).open_target.mem_nhds hcoordinate] with x hx
    exact hvalue x hx
  exact congrArg (fun derivative => derivative (SurfaceCalculus.direction index))
    (hlocal.fderiv_eq (𝕜 := ℝ))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def surfaceChartMetric (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) : SurfaceCalculus.MetricField :=
  fun coordinate => surface.coordinateMetric data center ((chartAt SurfacePoint center).symm coordinate)

theorem surfaceChartMetric_symmetric (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (coordinate : SurfacePoint) (first second : Fin 2) :
    surface.surfaceChartMetric data center coordinate first second =
      surface.surfaceChartMetric data center coordinate second first :=
  data.metric.symm _ _ _

theorem surfaceChartMetric_apply (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) {coordinate : SurfacePoint}
    (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) (first second : Fin 2) :
    surface.surfaceChartMetric data center coordinate first second =
      surface.inducedMetric data ((chartAt SurfacePoint center).symm coordinate)
        (surfaceCoordinateVector center first ((chartAt SurfacePoint center).symm coordinate))
        (surfaceCoordinateVector center second ((chartAt SurfacePoint center).symm coordinate)) := by
  rw [surfaceCoordinateVector_eq_symmL center first
      ((chartAt SurfacePoint center).map_target hcoordinate),
    surfaceCoordinateVector_eq_symmL center second
      ((chartAt SurfacePoint center).map_target hcoordinate)]
  simp only [surfaceChartMetric, coordinateMetric, coordinateDifferential, inducedMetric,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
    EuclideanSpace.basisFun_apply, SurfaceCalculus.direction]

theorem surfaceChartMetric_gram (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) {coordinate : SurfacePoint}
    (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    Matrix.gram ℝ (surfaceCoordinateBasis center hcoordinate) =
      surface.surfaceChartMetric data center coordinate := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  ext first second
  change surface.inducedMetric data ((chartAt SurfacePoint center).symm coordinate)
    (surfaceCoordinateBasis center hcoordinate first)
    (surfaceCoordinateBasis center hcoordinate second) = _
  rw [← surfaceCoordinateVector_eq_basis center hcoordinate first,
    ← surfaceCoordinateVector_eq_basis center hcoordinate second]
  exact (surface.surfaceChartMetric_apply data center hcoordinate first second).symm

theorem surfaceChartMetric_posDef (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) {coordinate : SurfacePoint}
    (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    (surface.surfaceChartMetric data center coordinate).PosDef := by
  apply surface.coordinateMetric_posDef data center
  simpa only [TangentBundle.trivializationAt_baseSet] using
    (chartAt SurfacePoint center).map_target hcoordinate

theorem surfaceChartMetric_contDiffAt (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) {coordinate : SurfacePoint}
    (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    ContDiffAt ℝ ∞ (surface.surfaceChartMetric data center) coordinate := by
  have hinverse := (contMDiffOn_chart_symm (I := 𝓡 2) (x := center) (n := ∞)).contMDiffAt
    ((chartAt SurfacePoint center).open_target.mem_nhds hcoordinate)
  apply contDiffAt_pi.2
  intro first
  apply contDiffAt_pi.2
  intro second
  exact ((surface.coordinateMetric_entry_contMDiffAt data center
    ((chartAt SurfacePoint center).symm coordinate) first second
      (by simpa only [TangentBundle.trivializationAt_baseSet] using
        (chartAt SurfacePoint center).map_target hcoordinate)).comp coordinate hinverse).contDiffAt

theorem surfaceCoordinateMetric_derivative (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (index first second : Fin 2)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    mvfderiv (I := 𝓡 2)
      (fun point => surface.inducedMetric data point (surfaceCoordinateVector center first point)
        (surfaceCoordinateVector center second point)) ((chartAt SurfacePoint center).symm coordinate)
      (surfaceCoordinateVector center index ((chartAt SurfacePoint center).symm coordinate)) =
      SurfaceCalculus.partialDerivative index
        (fun x => surface.surfaceChartMetric data center x first second) coordinate := by
  have hpoint := (chartAt SurfacePoint center).map_target hcoordinate
  apply surfaceCoordinateVector_derivative_of_eq center index hcoordinate
    ((surface.contMDiffAt_inducedMetric_apply data
      (surfaceCoordinateVector_smoothAt center first hpoint)
      (surfaceCoordinateVector_smoothAt center second hpoint)).mdifferentiableAt (by simp))
  intro x hx
  exact (surface.surfaceChartMetric_apply data center hx first second).symm

end EmbeddedSurface

end

end JSPPenrose
