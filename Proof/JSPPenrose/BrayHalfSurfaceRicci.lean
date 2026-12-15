import JSPPenrose.BrayHalfSurfaceTrace

/-! The Ricci contraction of an embedded surface is its Gaussian curvature times its metric. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Surf

open Bundle FiberBundle Filter Manifold Module Set
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]


theorem ricci (Y : EmbeddedSurface M S) (D : SmoothInitialData M) (p : S)
    (v : SurfaceTangent p) :
    Y.surfaceRicciValue D p v v = Y.gaussCurvature D p * Y.inducedMetric D p v v := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(Y.inducedSmoothRiemannianMetric D).toRiemannianMetric⟩
  let b : OrthonormalBasis (Fin 2) ℝ (SurfaceTangent p) :=
    (stdOrthonormalBasis ℝ (SurfaceTangent p)).reindex
      (finCongr (by change Module.finrank ℝ SurfacePoint = 2; simp [SurfacePoint]))
  have hb (i j : Fin 2) :
      Y.inducedMetric D p (b i) (b j) = if i = j then (1:ℝ) else 0 := b.inner_eq_ite i j
  have he (u w : SurfaceTangent p) : Y.inducedMetric D p u
      (Y.surfaceRiemannTensor D p u w u) = 0 := by
    have h := Y.surfaceRiemannTensor_skew_pairing D p u w u u
    rw [Y.inducedMetric_symmetric D p (Y.surfaceRiemannTensor D p u w u)] at h
    linarith
  have hs : Y.inducedMetric D p (b 1) (Y.surfaceRiemannTensor D p (b 1) (b 0) (b 0)) =
      Y.gaussCurvature D p := by
    have h := Y.surfaceRiemannTensor_skew_pairing D p (b 0) (b 1) (b 0) (b 1)
    rw [Y.inducedMetric_symmetric D p (Y.surfaceRiemannTensor D p (b 0) (b 1) (b 0)),
      ← Y.gaussCurvature_eq_sectional D p b] at h
    rw [Y.surfaceRiemannTensor_swap D p (b 0) (b 1),map_neg]
    linarith
  rw [Y.surfaceRicciValue_eq_sum D p b,← b.sum_repr v]
  simp only [Fin.sum_univ_two,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,
    Y.surfaceRiemannTensor_self D,map_zero,hb,he,hs,
    ← Y.gaussCurvature_eq_sectional D p b]
  norm_num
  ring

end JSPPenrose.BrayHalf.Surf
