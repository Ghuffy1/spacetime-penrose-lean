import JSPPenrose.BrayHalfSurfaceTrace

/-! A locally defined gradient field has symmetric covariant derivative. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Surf

open Bundle FiberBundle Filter Manifold Module Set
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

open EmbeddedSurface
variable (Y : EmbeddedSurface M S) (D : SmoothInitialData M) {p : S} {f : S → ℝ}
  {X : SurfaceVectorField S}

theorem hessian_symmetric (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ f p)
    (u v : SurfaceTangent p) :
    Y.surfaceHessian D f p u v = Y.surfaceHessian D f p v u := by
  let z := (chartAt SurfacePoint p) p
  have hp := mem_chart_source SurfacePoint p
  have hz : z ∈ (chartAt SurfacePoint p).target := (chartAt SurfacePoint p).map_source hp
  have he : (chartAt SurfacePoint p).symm z = p := (chartAt SurfacePoint p).left_inv hp
  let b := surfaceCoordinateBasis p hz
  have hs (i j : Fin 2) :
      Y.surfaceHessian D f p (b i) (b j) = Y.surfaceHessian D f p (b j) (b i) := by
    have hm (a : Fin 2) := (surfaceCoordinateVector_smoothAt p a
      ((chartAt SurfacePoint p).map_target hz)).mdifferentiableAt (by simp)
    have ht := Y.surfaceConnection_torsion_free D (hm i) (hm j)
    rw [surfaceCoordinateVector_commute p i j ((chartAt SurfacePoint p).map_target hz),
      sub_eq_zero] at ht
    have hf' : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ f ((chartAt SurfacePoint p).symm z) := by
      rwa [he]
    have h : Y.surfaceHessian D f ((chartAt SurfacePoint p).symm z) (b i) (b j) =
        Y.surfaceHessian D f ((chartAt SurfacePoint p).symm z) (b j) (b i) := by
      unfold b
      rw [← surfaceCoordinateVector_eq_basis p hz,← surfaceCoordinateVector_eq_basis p hz,
        Y.surfaceHessian_apply_of_field D hf' (hm j),Y.surfaceHessian_apply_of_field D hf' (hm i),
        surfaceScalar_coordinate_derivatives_commute p f i j hz hf',ht]
    rwa [he] at h
  rw [← b.sum_repr u,← b.sum_repr v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs]
  ring

structure ClosedField (Y : EmbeddedSurface M S) (D : SmoothInitialData M)
    (X : SurfaceVectorField S) : Prop where
  smooth : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (fun x => TotalSpace.mk' SurfacePoint x (X x))
  symmetric : ∀ p, ∀ u v : SurfaceTangent p, Y.inducedMetric D p
    (Y.surfaceConnection D X p u) v = Y.inducedMetric D p (Y.surfaceConnection D X p v) u

theorem closed_of_local_gradient
    (h : ∀ p, ∃ f : S → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ f ∧
      X =ᶠ[𝓝 p] Y.surfaceGradient D f) :
    ClosedField Y D X := by
  have hs : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (fun x => TotalSpace.mk' SurfacePoint x (X x)) := by
    intro p
    obtain ⟨f,hf,he⟩ := h p
    apply (Y.surfaceGradient_smoothAt D (hf p)).congr_of_eventuallyEq
    filter_upwards [he] with x hx
    rw [hx]
  refine ⟨hs,fun p u v => ?_⟩
  obtain ⟨f,hf,he⟩ := h p
  have hc := (Y.surfaceConnection D).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hs p).mdifferentiableAt (by simp))
    ((Y.surfaceGradient_smoothAt D (hf p)).mdifferentiableAt (by simp)) (by simp) he
  rw [hc]
  exact hessian_symmetric Y D (hf p) u v

end JSPPenrose.BrayHalf.Surf
