module

public import JSPPenrose.EmbeddedSurface
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
The metric induced by an actual smooth embedded surface is a smooth
Riemannian metric on its tangent bundle.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology Bundle

private theorem contMDiffAt_bilinearComp
    {X E F : Type*} [TopologicalSpace X] [ChartedSpace SurfacePoint X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : X → F →L[ℝ] F →L[ℝ] ℝ} {d : X → E →L[ℝ] F} {x : X}
    (hg : ContMDiffAt (𝓡 2) 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞ g x)
    (hd : ContMDiffAt (𝓡 2) 𝓘(ℝ, E →L[ℝ] F) ∞ d x) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun y => (g y).bilinearComp (d y) (d y)) x := by
  letI : NormedAddCommGroup (F →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (E →L[ℝ] F →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (F →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  have hfirst := hg.clm_comp hd
  let flipFirst : (E →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.flipₗᵢ ℝ E F ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hflipFirstSmooth : ContDiff ℝ ∞ flipFirst := by
    simpa +instances only using!
      (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
        (E := E →L[ℝ] F →L[ℝ] ℝ) (F := F →L[ℝ] E →L[ℝ] ℝ) flipFirst)
  have hflipFirst : ContMDiffAt (𝓡 2) 𝓘(ℝ, F →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun y => ((g y).comp (d y)).flip) x := by
    simpa only [flipFirst, Function.comp_def, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearMap.coe_flipₗᵢ] using
      hflipFirstSmooth.comp_contMDiffAt hfirst
  have hsecond := hflipFirst.clm_comp hd
  let flipSecond : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hflipSecondSmooth : ContDiff ℝ ∞ flipSecond := by
    simpa +instances only using!
      (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
        (E := E →L[ℝ] E →L[ℝ] ℝ) (F := E →L[ℝ] E →L[ℝ] ℝ) flipSecond)
  simpa only [flipSecond, Function.comp_def, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearMap.coe_flipₗᵢ,
    ContinuousLinearMap.bilinearComp] using
    hflipSecondSmooth.comp_contMDiffAt hsecond

namespace EmbeddedSurface

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

/-- Smooth surface vector fields push forward to smooth vectors along the embedding. -/
theorem contMDiffAt_differential_apply (surface : EmbeddedSurface M S)
    {v : ∀ point : S, SurfaceTangent point} {point : S}
    (hv : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, SurfacePoint)) ∞
      (fun y => TotalSpace.mk' SurfacePoint y (v y)) point) :
    ContMDiffAt (𝓡 2) ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint)) ∞
      (fun y => TotalSpace.mk' SpatialPoint (surface.map y)
        (surface.differential y (v y))) point := by
  have htangent := surface.smoothEmbedding.contMDiff.contMDiff_tangentMap
    (m := ∞) (by simp)
  exact htangent.contMDiffAt.comp point hv

/-- The induced metric evaluated on two smooth surface vector fields is smooth. -/
theorem contMDiffAt_inducedMetric_apply (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {v w : ∀ point : S, SurfaceTangent point} {point : S}
    (hv : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, SurfacePoint)) ∞
      (fun y => TotalSpace.mk' SurfacePoint y (v y)) point)
    (hw : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, SurfacePoint)) ∞
      (fun y => TotalSpace.mk' SurfacePoint y (w y)) point) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞
      (fun y => surface.inducedMetric data y (v y) (w y)) point := by
  have hg := data.metric.contMDiff.contMDiffAt.comp point
    surface.smoothEmbedding.contMDiff.contMDiffAt
  have hvalue : ContMDiffAt (𝓡 2) ((𝓡∂ 3).prod 𝓘(ℝ)) ∞
      (fun y => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (surface.map y)
        (data.metric.inner (surface.map y)
          (surface.differential y (v y)) (surface.differential y (w y)))) point := by
    exact hg.clm_bundle_apply₂ (F₁ := SpatialPoint) (F₂ := SpatialPoint)
      (surface.contMDiffAt_differential_apply hv)
      (surface.contMDiffAt_differential_apply hw)
  exact (contMDiffAt_totalSpace_iff.mp hvalue).2

/-- In bundle coordinates, the surface metric is the actual differential pullback. -/
theorem inducedMetric_inCoordinates (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center point : S)
    (hpoint : point ∈ (trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).baseSet)
    (himage : surface.map point ∈
      (trivializationAt SpatialPoint (SpatialTangent : M → Type _) (surface.map center)).baseSet) :
    ContinuousLinearMap.inCoordinates SurfacePoint (SurfaceTangent : S → Type _)
        (SurfacePoint →L[ℝ] ℝ) (fun y : S => SurfaceTangent y →L[ℝ] ℝ)
        center point center point (surface.inducedMetric data point) =
      (ContinuousLinearMap.inCoordinates SpatialPoint (SpatialTangent : M → Type _)
        (SpatialPoint →L[ℝ] ℝ) (fun y : M => SpatialTangent y →L[ℝ] ℝ)
        (surface.map center) (surface.map point) (surface.map center) (surface.map point)
        (data.metric.inner (surface.map point))).bilinearComp
        (inTangentCoordinates (𝓡 2) (𝓡∂ 3) id surface.map surface.differential center point)
        (inTangentCoordinates (𝓡 2) (𝓡∂ 3) id surface.map surface.differential center point) := by
  let eS := trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center
  let eM := trivializationAt SpatialPoint (SpatialTangent : M → Type _) (surface.map center)
  have hd (v : SurfacePoint) :
      eM.symm (surface.map point)
          (inTangentCoordinates (𝓡 2) (𝓡∂ 3) id surface.map surface.differential center point v) =
        surface.differential point (eS.symm point v) := by
    change eM.symm (surface.map point)
      (eM.continuousLinearMapAt ℝ (surface.map point)
        (surface.differential point (eS.symmL ℝ point v))) = _
    rw [eS.symmL_apply hpoint]
    exact eM.symm_linearMapAt himage _
  dsimp only [eS, eM] at hd
  ext v w
  rw [ContinuousLinearMap.bilinearComp_apply,
    inCoordinates_apply_eq₂ hpoint hpoint (by simp),
    inCoordinates_apply_eq₂ himage himage (by simp)]
  simpa only [Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply, inducedMetric_apply, hd]

/-- Smoothness of the induced bilinear section follows from the smooth embedding. -/
theorem inducedMetric_contMDiff (surface : EmbeddedSurface M S) (data : SmoothInitialData M) :
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, SurfacePoint →L[ℝ] SurfacePoint →L[ℝ] ℝ)) ∞
      (fun point => TotalSpace.mk' (SurfacePoint →L[ℝ] SurfacePoint →L[ℝ] ℝ)
        point (surface.inducedMetric data point)) := by
  intro center
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  let metricCoordinates := fun point =>
    ContinuousLinearMap.inCoordinates SpatialPoint (SpatialTangent : M → Type _)
      (SpatialPoint →L[ℝ] ℝ) (fun y : M => SpatialTangent y →L[ℝ] ℝ)
      (surface.map center) (surface.map point) (surface.map center) (surface.map point)
      (data.metric.inner (surface.map point))
  let differentialCoordinates :=
    inTangentCoordinates (𝓡 2) (𝓡∂ 3) id surface.map surface.differential center
  have hmetric : ContMDiffAt (𝓡 2)
      𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) ∞ metricCoordinates center := by
    have h := (contMDiffAt_hom_bundle _).mp
      (data.metric.contMDiff (surface.map center))
    exact h.2.comp center surface.smoothEmbedding.contMDiff.contMDiffAt
  have hdifferential : ContMDiffAt (𝓡 2)
      𝓘(ℝ, SurfacePoint →L[ℝ] SpatialPoint) ∞ differentialCoordinates center := by
    exact surface.smoothEmbedding.contMDiff.contMDiffAt.mfderiv_const (m := ∞) (by simp)
  apply (contMDiffAt_bilinearComp hmetric hdifferential).congr_of_eventuallyEq
  have hsurface : ∀ᶠ point in 𝓝 center,
      point ∈ (trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).baseSet :=
    (trivializationAt SurfacePoint (SurfaceTangent : S → Type _) center).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt _ _ _)
  have hambient : ∀ᶠ point in 𝓝 center, surface.map point ∈
      (trivializationAt SpatialPoint (SpatialTangent : M → Type _) (surface.map center)).baseSet :=
    surface.smoothEmbedding.contMDiff.continuous.continuousAt
      ((trivializationAt SpatialPoint (SpatialTangent : M → Type _)
        (surface.map center)).open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _))
  filter_upwards [hsurface, hambient] with point hpoint himage
  exact surface.inducedMetric_inCoordinates data center point hpoint himage

/-- Injectivity of the actual differential makes the induced unit ball bounded. -/
theorem inducedMetric_isVonNBounded (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (point : S) :
    Bornology.IsVonNBounded ℝ
      {v : SurfaceTangent point | surface.inducedMetric data point v v < 1} := by
  letI : FiniteDimensional ℝ (SpatialTangent (surface.map point)) := by
    change FiniteDimensional ℝ SpatialPoint
    infer_instance
  have hker : LinearMap.ker (surface.differential point).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr (surface.differential_injective point)
  obtain ⟨inverse, hinverse⟩ :=
    (surface.differential point).toLinearMap.exists_leftInverse_of_injective hker
  let inverseContinuous : SpatialTangent (surface.map point) →L[ℝ] SurfaceTangent point :=
    inverse.toContinuousLinearMap
  have hbounded := (data.metric.isVonNBounded (surface.map point)).image inverseContinuous
  apply Bornology.IsVonNBounded.subset (hs₂ := hbounded)
  intro v hv
  refine ⟨surface.differential point v, hv, ?_⟩
  change inverse ((surface.differential point).toLinearMap v) = v
  exact congrArg (fun f : SurfaceTangent point →ₗ[ℝ] SurfaceTangent point => f v) hinverse

/-- The intrinsic metric induced by the given ambient initial data. -/
def inducedSmoothRiemannianMetric (surface : EmbeddedSurface M S) (data : SmoothInitialData M) :
    ContMDiffRiemannianMetric (𝓡 2) ∞ SurfacePoint (SurfaceTangent : S → Type _) where
  inner := surface.inducedMetric data
  symm := surface.inducedMetric_symmetric data
  pos := surface.inducedMetric_pos data
  isVonNBounded := surface.inducedMetric_isVonNBounded data
  contMDiff := surface.inducedMetric_contMDiff data

@[simp] theorem inducedSmoothRiemannianMetric_inner (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (point : S) :
    (surface.inducedSmoothRiemannianMetric data).inner point =
      surface.inducedMetric data point := rfl

end EmbeddedSurface

end

end JSPPenrose
