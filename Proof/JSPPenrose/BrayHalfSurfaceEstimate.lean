import JSPPenrose.BrayHalfSurfaceBochner
import JSPPenrose.SurfaceLogLapseInterpolation

/-! Weighted Bochner estimate for the logarithmic drift of a principal eigenfunction. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Surf

open Bundle FiberBundle Filter Manifold Module Set
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

open MeasureTheory EmbeddedSurface
variable {Y : EmbeddedSurface M S} {D : SmoothInitialData M} {X : SurfaceVectorField S}
  {k e : ℝ}


theorem tangent_young (Y : EmbeddedSurface M S) (D : SmoothInitialData M)
    (hk : 0 < k) {p : S} (A B : SurfaceTangent p) :
    0 ≤ k⁻¹ * Y.inducedMetric D p A A + 2 * Y.inducedMetric D p A B +
      k * Y.inducedMetric D p B B := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(Y.inducedSmoothRiemannianMetric D).toRiemannianMetric⟩
  have h : 0 ≤ Y.inducedMetric D p (A + k • B) (A + k • B) :=
    real_inner_self_nonneg (x := A + k • B)
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul] at h
  rw [Y.inducedMetric_symmetric D p B A] at h
  field_simp
  linarith only [h]

theorem ClosedField.weighted (h : ClosedField Y D X)
    (he : ∀ p, Y.surfaceDivergence D X p - Y.inducedMetric D p (X p) (X p) = e)
    (hk : 0 < k) (p : S) (hp : 2*k ≤ Y.gaussCurvature D p) :
    let w := normWeight Y D X
    k * Y.inducedMetric D p (X p) (X p) ≤
      k⁻¹ * Y.inducedMetric D p (Y.surfaceGradient D w p) (Y.surfaceGradient D w p) +
      Y.surfaceLaplacian D w p := by
  let w := normWeight Y D X
  have hs := h.norm_smooth
  have hr : Y.surfaceDivergence D X = fun y => e + 2 * w y := by
    funext y
    unfold w normWeight
    linarith only [he y]
  have hd : mvfderiv (I := 𝓡 2) (Y.surfaceDivergence D X) p (X p) =
      2 * Y.inducedMetric D p (Y.surfaceGradient D w p) (X p) := by
    have hwm : MDifferentiableAt (𝓡 2) 𝓘(ℝ,ℝ) w p := (hs p).mdifferentiableAt (by simp)
    have h₂ : MDifferentiableAt (𝓡 2) 𝓘(ℝ,ℝ) (fun y => 2 * w y) p :=
      mdifferentiableAt_const.mul hwm
    rw [hr,Y.surfaceGradient_pairing,mvfderiv_fun_add mdifferentiableAt_const h₂,
      mvfderiv_fun_mul mdifferentiableAt_const hwm]
    simp only [mvfderiv_const,smul_zero,add_zero,zero_add,smul_apply,smul_eq_mul]
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(Y.inducedSmoothRiemannianMetric D).toRiemannianMetric⟩
  have hn : 0 ≤ Y.inducedMetric D p (X p) (X p) := real_inner_self_nonneg (x := X p)
  have hb := h.bochner p
  rw [hd] at hb
  linarith only [hb,mul_le_mul_of_nonneg_right hp hn,
    tangent_young Y D hk (Y.surfaceGradient D w p) (X p)]

end JSPPenrose.BrayHalf.Surf
