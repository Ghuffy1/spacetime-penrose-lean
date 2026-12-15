module

public import JSPPenrose.SurfaceGaussEquation
public import JSPPenrose.SurfaceGaussContraction

/-!
The Hessian of a restricted ambient scalar and its induced surface
Laplacian. The normal derivative enters through the actual Gauss
decomposition of the connection.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.UnitNormalField

noncomputable section

open Bundle FiberBundle Filter Manifold
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
variable {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

theorem surfaceHessian_restriction (normal : surface.UnitNormalField data)
    (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source) (function : M → ℝ)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function (surface.map point))
    (first second : SurfaceTangent point) :
    surface.surfaceHessian data (function ∘ surface.map) point first second =
      data.hessianTensor function (surface.map point)
        (surface.differential point first) (surface.differential point second) -
      normal.secondFundamentalForm point first second *
        mvfderiv (I := 𝓡∂ 3) function (surface.map point) (normal.value point) := by
  let firstField := extend SurfacePoint first
  let secondField := extend SurfacePoint second
  have hfirst := contMDiffAt_extend (𝓡 2) SurfacePoint first (k := ∞)
  have hsecond := contMDiffAt_extend (𝓡 2) SurfacePoint second (k := ∞)
  obtain ⟨ambientFirst, hambientFirst, hfirstEqual⟩ :=
    surface.exists_smooth_tangent_extension point firstField hfirst
  obtain ⟨ambientSecond, hambientSecond, hsecondEqual⟩ :=
    surface.exists_smooth_tangent_extension point secondField hsecond
  have hfirstValue : ambientFirst (surface.map point) = surface.differential point first := by
    simpa only [firstField, extend_apply_self] using hfirstEqual.self_of_nhds
  have hsecondValue : ambientSecond (surface.map point) = surface.differential point second := by
    simpa only [secondField, extend_apply_self] using hsecondEqual.self_of_nhds
  have hsurface := surface.surfaceHessian_apply_of_field data
    (hfunction.comp point surface.smoothEmbedding.contMDiff.contMDiffAt)
    (hsecond.mdifferentiableAt (by simp)) first
  simp only [extend_apply_self] at hsurface
  have hambient := data.hessianTensor_apply_of_field hfunction
    (hambientSecond.mdifferentiableAt (by simp)) (surface.differential point first)
  rw [hsecondValue] at hambient
  have hsecondDerivative := surface.secondScalarDerivative_of_tangent_extensions function
    firstField secondField ambientFirst ambientSecond (hfunction.of_le (by simp))
    (hambientSecond.of_le (by simp)) hfirstEqual.self_of_nhds hsecondEqual
  simp only [firstField, extend_apply_self] at hsecondDerivative
  rw [hfirstValue] at hsecondDerivative
  have hconnection := normal.ambientConnection_eq_tangent_sub_normal chart hpoint
    firstField secondField ambientFirst ambientSecond
    (hfirst.of_le (by simp)) (hsecond.of_le (by simp))
    (hambientFirst.of_le (by simp)) (hambientSecond.of_le (by simp)) hfirstEqual hsecondEqual
  simp only [firstField, secondField, extend_apply_self] at hconnection
  rw [hfirstValue] at hconnection
  rw [hconnection, map_sub, map_smul, smul_eq_mul, hsecondDerivative] at hambient
  have hchain := mvfderiv_comp_apply point (hfunction.mdifferentiableAt (by simp))
    (surface.smoothEmbedding.contMDiff.mdifferentiableAt (by simp))
    (surface.surfaceConnection data secondField point first)
  change mvfderiv (I := 𝓡 2) (function ∘ surface.map) point
      (surface.surfaceConnection data (extend SurfacePoint second) point first) =
    mvfderiv (I := 𝓡∂ 3) function (surface.map point)
      (surface.differential point
        (surface.surfaceConnection data (extend SurfacePoint second) point first)) at hchain
  rw [← hchain] at hambient
  linarith

theorem surfaceLaplacian_restriction (normal : surface.UnitNormalField data)
    (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source) (function : M → ℝ)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function (surface.map point)) :
    surface.surfaceLaplacian data (function ∘ surface.map) point =
      data.laplacian function (surface.map point) -
      data.hessianTensor function (surface.map point) (normal.value point) (normal.value point) -
      normal.meanCurvature point *
        mvfderiv (I := 𝓡∂ 3) function (surface.map point) (normal.value point) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let tangentBasis : OrthonormalBasis (Fin 2) ℝ (SurfaceTangent point) :=
    (stdOrthonormalBasis ℝ (SurfaceTangent point)).reindex
      (finCongr (by change Module.finrank ℝ SurfacePoint = 2; simp [SurfacePoint]))
  obtain ⟨ambientBasis, hnormal, hfirst, hsecond⟩ :=
    surface.exists_normal_adapted_basis data point (normal.value point)
      (normal.isUnitNormal point) tangentBasis
  have hlaplacian := data.laplacian_eq_sum function (surface.map point) ambientBasis
  rw [Fin.sum_univ_three] at hlaplacian
  rw [hnormal, hfirst, hsecond] at hlaplacian
  rw [surface.surfaceLaplacian_eq_sum data _ point tangentBasis]
  simp_rw [normal.surfaceHessian_restriction chart hpoint function hfunction]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← normal.meanCurvature_eq_secondFundamentalForm_sum point tangentBasis]
  simp only [Fin.sum_univ_two]
  linarith

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
