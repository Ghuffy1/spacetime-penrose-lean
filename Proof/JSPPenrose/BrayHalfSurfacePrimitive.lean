import JSPPenrose.BrayHalfSurfaceVanishing
import JSPPenrose.BrayHalfSurfaceLocal
import JSPPenrose.SurfacePrincipalEigenfunction

/-! On a closed surface of positive Gauss curvature, local potentials differing by
additive constants are the restrictions up to constants of one smooth real potential. -/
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


structure LocalPotentials (θ : S → S → ℝ) : Prop where
  smooth : ∀ p, ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (θ p)
  overlap : ∀ p, ∀ᶠ x in 𝓝 p, ∃ a, θ p =ᶠ[𝓝 x] fun y => a + θ x y

variable {θ : S → S → ℝ}

theorem LocalPotentials.agree (h : LocalPotentials θ)
    (Y : EmbeddedSurface M S) (D : SmoothInitialData M) (p : S) :
    (fun x => Y.surfaceGradient D (θ x) x) =ᶠ[𝓝 p] Y.surfaceGradient D (θ p) := by
  filter_upwards [h.overlap p] with x hx
  obtain ⟨a,ha⟩ := hx
  have he : mvfderiv (I := 𝓡 2) (θ p) x =
      mvfderiv (I := 𝓡 2) (fun y => a + θ x y) x :=
    ha.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ,ℝ))
  rw [mvfderiv_fun_add mdifferentiableAt_const ((h.smooth x x).mdifferentiableAt (by simp)),
    mvfderiv_const,zero_add] at he
  unfold surfaceGradient
  rw [he]

theorem LocalPotentials.shift (h : LocalPotentials θ) (Y : EmbeddedSurface M S)
    (D : SmoothInitialData M) {u : S → ℝ} (hu : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ u)
    (hp : ∀ x, 0 < u x) :
    ClosedField Y D (Y.surfaceGroundStateDrift D (fun x => Y.surfaceGradient D (θ x) x) u) := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(Y.inducedSmoothRiemannianMetric D).toRiemannianMetric⟩
  let f := Real.log ∘ u
  have hf := surface_log_contMDiff hu (fun x => (hp x).ne')
  apply closed_of_local_gradient
  intro p
  refine ⟨θ p - f,(h.smooth _).sub hf,?_⟩
  filter_upwards [h.agree Y D p] with x hx
  change Y.surfaceGradient D (θ x) x - Y.surfaceLogarithmicGradient D u x = _
  rw [hx,← Y.surfaceGradient_log D u x ((hu x).mdifferentiableAt (by simp)) (hp x).ne']
  unfold surfaceGradient
  rw [mvfderiv_sub ((h.smooth p x).mdifferentiableAt (by simp))
    ((hf x).mdifferentiableAt (by simp)),map_sub]

variable [T2Space M] [T2Space S] [CompactSpace S]
local instance BrayHalfSurfacePrimitiveMeas : MeasurableSpace M := borel M
local instance BrayHalfSurfacePrimitiveBorel : BorelSpace M := ⟨rfl⟩
local instance BrayHalfSurfacePrimitiveMeasS : MeasurableSpace S := borel S
local instance BrayHalfSurfacePrimitiveBorelS : BorelSpace S := ⟨rfl⟩

theorem LocalPotentials.primitive [PreconnectedSpace S] [Nonempty S]
    (h : LocalPotentials θ) (Y : EmbeddedSurface M S) (D : SmoothInitialData M)
    (hk : ∀ p, 0 < Y.gaussCurvature D p) :
    ∃ f : S → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ f ∧
      ∀ p, ∃ a, θ p =ᶠ[𝓝 p] fun y => a + f y := by
  let A := fun x => Y.surfaceGradient D (θ x) x
  have ha : ClosedField Y D A := closed_of_local_gradient Y D
    fun p => ⟨θ p,h.smooth p,h.agree Y D p⟩
  obtain ⟨e,u,hu,hp,he⟩ := SurfaceEnergy.exists_smooth_positive_surface_drift_eigenfunction Y D
    (fun _ => 0) contMDiff_const A ha.smooth
  have hb := h.shift Y D hu hp
  have hz (p : S) : Y.surfaceGroundStateDrift D A u p = 0 := by
    apply hb.vanish (e := e) _ hk p
    intro x
    simpa only [zero_add] using Y.surfaceGroundStateDrift_of_eigenfunction D
      (fun _ => 0) A u e x (hu x) (hp x) (ha.smooth x) (he x)
  have hf := surface_log_contMDiff hu (fun x => (hp x).ne')
  refine ⟨Real.log ∘ u,hf,fun p => difference_near Y D (h.smooth p) hf ?_⟩
  filter_upwards [h.agree Y D p] with x hx
  rw [← hx,Y.surfaceGradient_log D u x ((hu x).mdifferentiableAt (by simp)) (hp x).ne']
  exact sub_eq_zero.mp (hz x)

end JSPPenrose.BrayHalf.Surf
