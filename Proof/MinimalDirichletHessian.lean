import JSPPenrose.SurfaceHessianRestriction
import JSPPenrose.FiniteScalarCalculus
import JSPPenrose.NormalCoordinateGradient

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.EmbeddedSurface.UnitNormalField
open Bundle FiberBundle Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
variable {surf : EmbeddedSurface M S} {data : SmoothInitialData M}

private theorem tangent_dirichlet_differential (p : S) (F : M → ℝ) (c : ℝ)
    (hF : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) F (surf.map p))
    (htrace : ∀ᶠ y in 𝓝 p, F (surf.map y) = c) (v : SurfaceTangent p) :
    mvfderiv (I := 𝓡∂ 3) F (surf.map p) (surf.differential p v) = 0 := by
  have h := surf.scalarDerivative_eq_of_eventuallyEq_on_surface p hF
    (mdifferentiableAt_const (c := c)) htrace v
  simpa only [mvfderiv_const,zero_apply] using h

theorem gradient_of_constant_surface_trace (ν : surf.UnitNormalField data) (p : S)
    (F : M → ℝ) (c : ℝ) (hF : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) F (surf.map p))
    (htrace : ∀ᶠ y in 𝓝 p, F (surf.map y) = c) :
    data.gradient F (surf.map p) = (mvfderiv (I := 𝓡∂ 3) F (surf.map p) (ν.value p)) • ν.value p := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : RiemannianBundle (SurfaceTangent : S → Type _) := ⟨(surf.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let tb := (stdOrthonormalBasis ℝ (SurfaceTangent p)).reindex
    (finCongr (by change Module.finrank ℝ SurfacePoint = 2; simp [SurfacePoint]))
  obtain ⟨ab,h0,h1,h2⟩ := surf.exists_normal_adapted_basis data p (ν.value p) (ν.isUnitNormal p) tb
  rw [data.gradient_eq_sum F (surf.map p) ab,Fin.sum_univ_three,h0,h1,h2,
    tangent_dirichlet_differential p F c hF htrace (tb 0),
    tangent_dirichlet_differential p F c hF htrace (tb 1)]
  simp

theorem hessian_of_constant_surface_trace (ν : surf.UnitNormalField data) (p : S)
    (F : M → ℝ) (c : ℝ)
    (hF : ∀ᶠ y in 𝓝 p, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (surf.map y))
    (htrace : ∀ᶠ y in 𝓝 p, F (surf.map y) = c) (u v : SurfaceTangent p) :
    data.hessianTensor F (surf.map p) (surf.differential p u) (surf.differential p v) =
      (mvfderiv (I := 𝓡∂ 3) F (surf.map p) (ν.value p)) * ν.secondFundamentalForm p u v := by
  let V := extend SurfacePoint v
  obtain ⟨Y,hY,hagree⟩ := surf.exists_smooth_tangent_extension p V (contMDiffAt_extend (𝓡 2) SurfacePoint v)
  have hYp : Y (surf.map p) = surf.differential p v := by
    simpa only [V,extend_apply_self] using hagree.self_of_nhds
  have hYd := hY.mdifferentiableAt (by simp)
  have hgrad := (data.gradient_contMDiffAt_one hF.self_of_nhds).mdifferentiableAt (by norm_num)
  have hpair := SmoothInitialData.tensorEvaluation_mdifferentiableAt
    (data.metric.contMDiff.mdifferentiableAt (x := surf.map p) (by simp)) hgrad hYd
  have htang : ∀ᶠ y in 𝓝 p, data.metric.inner (surf.map y) (ν.value y) (Y (surf.map y)) = 0 := by
    filter_upwards [hagree] with y hy
    rw [hy]
    exact (ν.isUnitNormal y).2 _
  have hzero : ∀ᶠ y in 𝓝 p, data.metric.inner (surf.map y) (data.gradient F (surf.map y)) (Y (surf.map y)) = 0 := by
    filter_upwards [hagree,hF,htrace.eventually_nhds] with y hy hfy hty
    rw [hy,data.gradient_pairing]
    exact tangent_dirichlet_differential y F c (hfy.mdifferentiableAt (by norm_num)) hty _
  have hd := surf.scalarDerivative_eq_of_eventuallyEq_on_surface p hpair
    (mdifferentiableAt_const (c := (0:ℝ))) hzero u
  have hmetric := data.connection_metricDerivative_zero (surf.differential p u) hgrad hYd
  unfold SmoothInitialData.tensorDerivativeOnFields at hmetric
  rw [hd] at hmetric
  simp only [mvfderiv_const,zero_apply] at hmetric
  have hn := ν.normalComponent_connection_of_tangent p Y hYd htang u v hYp
  have hg := ν.gradient_of_constant_surface_trace p F c
    (hF.self_of_nhds.mdifferentiableAt (by norm_num)) htrace
  rw [hYp] at hmetric
  change 0 - data.hessianTensor F (surf.map p) (surf.differential p u) (surf.differential p v) -
    data.metric.inner (surf.map p) (data.gradient F (surf.map p))
      (data.connection Y (surf.map p) (surf.differential p u)) = 0 at hmetric
  rw [hg,map_smul,_root_.smul_apply,smul_eq_mul,hn] at hmetric
  linarith

theorem laplacian_of_constant_surface_trace (ν : surf.UnitNormalField data) (p : S)
    (F : M → ℝ) (c : ℝ)
    (hF : ∀ᶠ y in 𝓝 p, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (surf.map y))
    (htrace : ∀ᶠ y in 𝓝 p, F (surf.map y) = c) :
    data.laplacian F (surf.map p) =
      data.hessianTensor F (surf.map p) (ν.value p) (ν.value p) +
      (mvfderiv (I := 𝓡∂ 3) F (surf.map p) (ν.value p)) * ν.meanCurvature p := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : RiemannianBundle (SurfaceTangent : S → Type _) := ⟨(surf.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let tb := (stdOrthonormalBasis ℝ (SurfaceTangent p)).reindex
    (finCongr (by change Module.finrank ℝ SurfacePoint = 2; simp [SurfacePoint]))
  obtain ⟨ab,h0,h1,h2⟩ := surf.exists_normal_adapted_basis data p (ν.value p) (ν.isUnitNormal p) tb
  rw [data.laplacian_eq_sum F (surf.map p) ab,Fin.sum_univ_three,h0,h1,h2,
    ν.hessian_of_constant_surface_trace p F c hF htrace (tb 0) (tb 0),
    ν.hessian_of_constant_surface_trace p F c hF htrace (tb 1) (tb 1),
    ν.meanCurvature_eq_secondFundamentalForm_sum p tb, Fin.sum_univ_two]
  ring

end JSPPenrose.EmbeddedSurface.UnitNormalField
