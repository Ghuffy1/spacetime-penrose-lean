import JSPPenrose.BrayHalfSurfaceClosed
import JSPPenrose.BrayHalfSurfaceRicci

/-! Bochner's inequality on the surface, for locally exact fields. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Surf

open Bundle FiberBundle Filter Manifold Module Set
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

variable {Y : EmbeddedSurface M S} {D : SmoothInitialData M} {X : SurfaceVectorField S}

def normWeight (Y : EmbeddedSurface M S) (D : SmoothInitialData M)
    (X : SurfaceVectorField S) (p : S) : ℝ := 1/2 * Y.inducedMetric D p (X p) (X p)

theorem ClosedField.norm_smooth (h : ClosedField Y D X) :
    ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (normWeight Y D X) :=
  fun p => contMDiffAt_const.mul (Y.contMDiffAt_inducedMetric_apply D (h.smooth p) (h.smooth p))

theorem ClosedField.norm_gradient (h : ClosedField Y D X) :
    Y.surfaceGradient D (normWeight Y D X) = Y.surfaceCovariantDerivative D X X := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(Y.inducedSmoothRiemannianMetric D).toRiemannianMetric⟩
  funext p
  apply ext_inner_right ℝ
  intro v
  change Y.inducedMetric D p (Y.surfaceGradient D (normWeight Y D X) p) v =
    Y.inducedMetric D p (Y.surfaceConnection D X p (X p)) v
  have hd := (h.smooth p).mdifferentiableAt (by simp)
  have hm := Y.surfaceConnection_metricDerivative D v hd hd
  rw [Y.inducedMetric_symmetric D p (X p)] at hm
  rw [Y.surfaceGradient_pairing]
  unfold normWeight
  rw [mvfderiv_fun_mul mdifferentiableAt_const
      ((Y.contMDiffAt_inducedMetric_apply D (h.smooth p) (h.smooth p)).mdifferentiableAt (by simp))]
  simp only [mvfderiv_const,smul_zero,add_zero,smul_apply,smul_eq_mul]
  rw [hm,h.symmetric p v]
  ring

theorem ClosedField.trace_nonneg (h : ClosedField Y D X) (p : S) :
    0 ≤ LinearMap.trace ℝ (SurfaceTangent p)
      ((Y.surfaceConnection D X p).comp (Y.surfaceConnection D X p)).toLinearMap := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(Y.inducedSmoothRiemannianMetric D).toRiemannianMetric⟩
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ (SurfaceTangent p))]
  apply Finset.sum_nonneg
  intro i _
  let v := stdOrthonormalBasis ℝ (SurfaceTangent p) i
  change 0 ≤ Y.inducedMetric D p v (Y.surfaceConnection D X p (Y.surfaceConnection D X p v))
  rw [Y.inducedMetric_symmetric,h.symmetric]
  exact real_inner_self_nonneg (x := Y.surfaceConnection D X p v)

theorem ClosedField.bochner (h : ClosedField Y D X) (p : S) :
    mvfderiv (I := 𝓡 2) (Y.surfaceDivergence D X) p (X p) +
      Y.gaussCurvature D p * Y.inducedMetric D p (X p) (X p) ≤
      Y.surfaceLaplacian D (normWeight Y D X) p := by
  rw [EmbeddedSurface.surfaceLaplacian,h.norm_gradient,
    vectorDivergence_derivative_self Y D (h.smooth p),ricci]
  linarith only [h.trace_nonneg p]

end JSPPenrose.BrayHalf.Surf
