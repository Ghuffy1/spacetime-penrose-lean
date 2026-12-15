module

public import JSPPenrose.EmbeddedSurface
public import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
The scalar action of a manifold Lie bracket is the commutator of the two
directional derivatives. The proof transports the identity through an
actual smooth coordinate chart to the vector-space identity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem scalarDerivative_pullback_in_chart (chart : OpenPartialHomeomorph M E)
    (hdifferentiable : chart.MDifferentiable I 𝓘(ℝ, E))
    {coordinate : E} (hcoordinate : coordinate ∈ chart.target)
    (field : ∀ point : M, TangentSpace I point) (function : M → ℝ)
    (hfunction : MDifferentiableAt I 𝓘(ℝ, ℝ) function (chart.symm coordinate)) :
    fderiv ℝ (function ∘ chart.symm) coordinate
      (VectorField.mpullback 𝓘(ℝ, E) I chart.symm field coordinate) =
      mvfderiv (I := I) function (chart.symm coordinate) (field (chart.symm coordinate)) := by
  have hinverse : (mfderiv 𝓘(ℝ, E) I chart.symm coordinate).IsInvertible :=
    ⟨hdifferentiable.symm.mfderiv hcoordinate, rfl⟩
  have hchain := mvfderiv_comp_apply coordinate hfunction
    (hdifferentiable.mdifferentiableAt_symm hcoordinate)
    (VectorField.mpullback 𝓘(ℝ, E) I chart.symm field coordinate)
  rw [mvfderiv_eq_fderiv] at hchain
  change fderiv ℝ (function ∘ chart.symm) coordinate
      ((mfderiv 𝓘(ℝ, E) I chart.symm coordinate).inverse
        (field (chart.symm coordinate))) =
    mvfderiv (I := I) function (chart.symm coordinate)
      ((mfderiv 𝓘(ℝ, E) I chart.symm coordinate)
        ((mfderiv 𝓘(ℝ, E) I chart.symm coordinate).inverse
          (field (chart.symm coordinate)))) at hchain
  rwa [hinverse.self_apply_inverse] at hchain

theorem scalarLieBracket_apply_in_chart (chart : OpenPartialHomeomorph M E)
    (hchart : ContMDiffOn I 𝓘(ℝ, E) ∞ chart chart.source)
    (hinverse : ContMDiffOn 𝓘(ℝ, E) I ∞ chart.symm chart.target)
    {point : M} (hpoint : point ∈ chart.source)
    (function : M → ℝ) (first second : ∀ point : M, TangentSpace I point)
    (hfunction : ContMDiffAt I 𝓘(ℝ, ℝ) 2 function point)
    (hfirst : ContMDiffAt I I.tangent 1
      (fun x => TotalSpace.mk' E x (first x)) point)
    (hsecond : ContMDiffAt I I.tangent 1
      (fun x => TotalSpace.mk' E x (second x)) point) :
    mvfderiv (I := I) function point (VectorField.mlieBracket I first second point) =
      mvfderiv (I := I)
        (fun x => mvfderiv (I := I) function x (second x)) point (first point) -
      mvfderiv (I := I)
        (fun x => mvfderiv (I := I) function x (first x)) point (second point) := by
  letI : IsManifold I (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold I 2 M)
  let coordinate := chart point
  have hcoordinate : coordinate ∈ chart.target := chart.map_source hpoint
  have hback : chart.symm coordinate = point := chart.left_inv hpoint
  have hdifferentiable : chart.MDifferentiable I 𝓘(ℝ, E) :=
    ⟨hchart.mdifferentiableOn (by simp), hinverse.mdifferentiableOn (by simp)⟩
  have hinverseAt := hinverse.contMDiffAt (chart.open_target.mem_nhds hcoordinate)
  have hinvertible : (mfderiv 𝓘(ℝ, E) I chart.symm coordinate).IsInvertible :=
    ⟨hdifferentiable.symm.mfderiv hcoordinate, rfl⟩
  let firstCoordinate := VectorField.mpullback 𝓘(ℝ, E) I chart.symm first
  let secondCoordinate := VectorField.mpullback 𝓘(ℝ, E) I chart.symm second
  have hfirstAt : ContMDiffAt I I.tangent 1
      (fun x => TotalSpace.mk' E x (first x)) (chart.symm coordinate) := by
    rwa [hback]
  have hsecondAt : ContMDiffAt I I.tangent 1
      (fun x => TotalSpace.mk' E x (second x)) (chart.symm coordinate) := by
    rwa [hback]
  have hfunctionAt : ContMDiffAt I 𝓘(ℝ, ℝ) 2 function (chart.symm coordinate) := by
    rwa [hback]
  have hfirstPull := hfirstAt.mpullback_vectorField_preimage hinverseAt hinvertible (by simp)
  have hsecondPull := hsecondAt.mpullback_vectorField_preimage hinverseAt hinvertible (by simp)
  have hfirstCoordinate : DifferentiableAt ℝ firstCoordinate coordinate :=
    ((contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).contMDiffAt.comp coordinate
      hfirstPull).contDiffAt.differentiableAt (by simp)
  have hsecondCoordinate : DifferentiableAt ℝ secondCoordinate coordinate :=
    ((contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).contMDiffAt.comp coordinate
      hsecondPull).contDiffAt.differentiableAt (by simp)
  have hfunctionCoordinate : ContDiffAt ℝ 2 (function ∘ chart.symm) coordinate :=
    (hfunctionAt.comp coordinate (hinverseAt.of_le (by simp))).contDiffAt
  have hbracket := VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, E)) (I' := I)
    (f := chart.symm) (V := first) (W := second)
    (hfirstAt.mdifferentiableAt (by simp)) (hsecondAt.mdifferentiableAt (by simp))
    hinverseAt (by simp)
  have haction (field : ∀ x : M, TangentSpace I x) :
      (fun z => fderiv ℝ (function ∘ chart.symm) z
        (VectorField.mpullback 𝓘(ℝ, E) I chart.symm field z)) =ᶠ[𝓝 coordinate]
      (fun x => mvfderiv (I := I) function x (field x)) ∘ chart.symm := by
    have hnear : ∀ᶠ x in 𝓝 point, ContMDiffAt I 𝓘(ℝ, ℝ) 1 function x :=
      (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
        (hfunction.of_le (by simp))
    have hnearCoordinate := hinverseAt.continuousAt.eventually (by simpa only [hback] using hnear)
    filter_upwards [chart.open_target.mem_nhds hcoordinate, hnearCoordinate] with z hz hsmooth
    exact scalarDerivative_pullback_in_chart chart hdifferentiable hz field function
      (hsmooth.mdifferentiableAt (by simp))
  have hsecondAction := congrArg
    (fun derivative : E →L[ℝ] ℝ => derivative (firstCoordinate coordinate))
    ((haction second).fderiv_eq (𝕜 := ℝ))
  have hfirstAction := congrArg
    (fun derivative : E →L[ℝ] ℝ => derivative (secondCoordinate coordinate))
    ((haction first).fderiv_eq (𝕜 := ℝ))
  have hsecondDerivative := scalarDerivative_pullback_in_chart chart hdifferentiable hcoordinate
    first (fun x => mvfderiv (I := I) function x (second x))
    ((hfunctionAt.mvfderiv (m := 1) hsecondAt (by norm_num)).mdifferentiableAt (by norm_num))
  have hfirstDerivative := scalarDerivative_pullback_in_chart chart hdifferentiable hcoordinate
    second (fun x => mvfderiv (I := I) function x (first x))
    ((hfunctionAt.mvfderiv (m := 1) hfirstAt (by norm_num)).mdifferentiableAt (by norm_num))
  have hbracketAction := scalarDerivative_pullback_in_chart chart hdifferentiable hcoordinate
    (VectorField.mlieBracket I first second) function (hfunctionAt.mdifferentiableAt (by simp))
  rw [hbracket] at hbracketAction
  have hcoordinateIdentity := VectorField.fderiv_apply_lieBracket hfunctionCoordinate
    (by simp) hfirstCoordinate hsecondCoordinate
  change fderiv ℝ (function ∘ chart.symm) coordinate
      (VectorField.lieBracket ℝ firstCoordinate secondCoordinate coordinate) = _ at hcoordinateIdentity
  have hmodelBracket : VectorField.mlieBracket 𝓘(ℝ, E)
      firstCoordinate secondCoordinate coordinate =
      VectorField.lieBracket ℝ firstCoordinate secondCoordinate coordinate := by
    rw [← VectorField.mlieBracketWithin_univ,
      VectorField.mlieBracketWithin_eq_lieBracketWithin, VectorField.lieBracketWithin_univ]
  change fderiv ℝ (function ∘ chart.symm) coordinate
    (VectorField.mlieBracket 𝓘(ℝ, E) firstCoordinate secondCoordinate coordinate) = _
    at hbracketAction
  rw [hmodelBracket] at hbracketAction
  rw [hsecondAction, hfirstAction] at hcoordinateIdentity
  rw [hsecondDerivative, hfirstDerivative] at hcoordinateIdentity
  rw [hback] at hbracketAction hcoordinateIdentity
  exact hbracketAction.symm.trans hcoordinateIdentity

end

end JSPPenrose

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Manifold
open scoped Topology ContDiff Manifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem surfaceScalarLieBracket_apply {point : S} (function : S → ℝ)
    (first second : ∀ x : S, SurfaceTangent x)
    (hfunction : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) 2 function point)
    (hfirst : ContMDiffAt (𝓡 2) (𝓡 2).tangent 1
      (fun x => TotalSpace.mk' SurfacePoint x (first x)) point)
    (hsecond : ContMDiffAt (𝓡 2) (𝓡 2).tangent 1
      (fun x => TotalSpace.mk' SurfacePoint x (second x)) point) :
    mvfderiv (I := 𝓡 2) function point
        (VectorField.mlieBracket (𝓡 2) first second point) =
      mvfderiv (I := 𝓡 2) (fun x => mvfderiv (I := 𝓡 2) function x (second x))
          point (first point) -
        mvfderiv (I := 𝓡 2) (fun x => mvfderiv (I := 𝓡 2) function x (first x))
          point (second point) :=
  JSPPenrose.scalarLieBracket_apply_in_chart (chartAt SurfacePoint point)
    (contMDiffOn_chart (I := 𝓡 2)) (contMDiffOn_chart_symm (I := 𝓡 2))
    (mem_chart_source SurfacePoint point) function first second hfunction hfirst hsecond

end

end JSPPenrose.EmbeddedSurface

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Manifold
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem scalarLieBracket_apply (chart : SmoothCoordinateChart M)
    {point : M} (hpoint : point ∈ chart.chart.source) (function : M → ℝ)
    (first second : SpatialVectorField M)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)
    (hfirst : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun x => TotalSpace.mk' SpatialPoint x (first x)) point)
    (hsecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun x => TotalSpace.mk' SpatialPoint x (second x)) point) :
    mvfderiv (I := 𝓡∂ 3) function point
        (VectorField.mlieBracket (𝓡∂ 3) first second point) =
      mvfderiv (I := 𝓡∂ 3) (fun x => mvfderiv (I := 𝓡∂ 3) function x (second x))
          point (first point) -
        mvfderiv (I := 𝓡∂ 3) (fun x => mvfderiv (I := 𝓡∂ 3) function x (first x))
          point (second point) :=
  JSPPenrose.scalarLieBracket_apply_in_chart chart.chart chart.chart_smooth chart.inverse_smooth
    hpoint function first second hfunction hfirst hsecond

end

end JSPPenrose.SmoothCoordinateChart
