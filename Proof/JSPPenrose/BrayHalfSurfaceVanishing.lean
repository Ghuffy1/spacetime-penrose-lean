import JSPPenrose.BrayHalfSurfaceEstimate
import JSPPenrose.StabilityGreenIdentity
import JSPPenrose.SurfaceAreaPositivity

/-! The exponential test eliminates the drift term without solving a Poisson equation. -/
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

variable [T2Space M] [T2Space S] [CompactSpace S]
local instance BrayHalfSurfaceVanishingMeas : MeasurableSpace M := borel M
local instance BrayHalfSurfaceVanishingBorel : BorelSpace M := ⟨rfl⟩
local instance BrayHalfSurfaceVanishingMeasS : MeasurableSpace S := borel S
local instance BrayHalfSurfaceVanishingBorelS : BorelSpace S := ⟨rfl⟩

theorem ClosedField.vanish (h : ClosedField Y D X)
    (he : ∀ p, Y.surfaceDivergence D X p - Y.inducedMetric D p (X p) (X p) = e)
    (hk : ∀ p, 0 < Y.gaussCurvature D p) (p : S) :
    X p = 0 := by
  let : Nonempty S := ⟨p⟩
  obtain ⟨δ,hδ,hle⟩ := isCompact_univ.exists_forall_le'
    (Y.gaussCurvature_smooth D).continuous.continuousOn (fun x _ => hk x)
  let k := δ/2
  have hk' : 0 < k := half_pos hδ
  have hb (x) : 2*k ≤ Y.gaussCurvature D x := by
    unfold k
    linarith only [hle x (mem_univ x)]
  let : Measure.IsOpenPosMeasure (Y.inducedAreaMeasure D) := Y.inducedAreaMeasure_isOpenPosMeasure D
  let w := normWeight Y D X
  let φ : ℝ → ℝ := fun r => Real.exp (k⁻¹ * r)
  have hφ (x : ℝ) : HasDerivAt φ (Real.exp (k⁻¹*x) * k⁻¹) x := by
    simpa [φ] using ((hasDerivAt_id' x).const_mul k⁻¹).exp
  have hw : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ w := h.norm_smooth
  have ht : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (φ ∘ w) :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hw)
  let g := fun x => Y.inducedMetric D x (Y.surfaceGradient D (φ ∘ w) x)
      (Y.surfaceGradient D w x) + (φ ∘ w) x * Y.surfaceLaplacian D w x
  have hc : Continuous g := (Y.surface_gradient_pairing_continuous D ht hw).add
    (ht.continuous.mul (show ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (Y.surfaceLaplacian D w) from
      fun x => Y.surfaceLaplacian_smoothAt D (hw x)).continuous)
  have hi : (∫ x, g x ∂Y.inducedAreaMeasure D) = 0 := by
    have hi := Y.integral_surfaceGreenIntegrand_eq_zero D w (φ ∘ w) hw ht
    simpa only [g,surfaceGreenIntegrand,Y.surfaceGradient_pairing] using hi
  have hl (x : S) : φ (w x) * (k * Y.inducedMetric D x (X x) (X x)) ≤ g x := by
    apply (mul_le_mul_of_nonneg_left (h.weighted he hk' x (hb x))
      (Real.exp_pos (k⁻¹ * w x)).le).trans
    unfold g
    rw [Y.surfaceGradient_real_comp D φ w x (hφ _).differentiableAt
      ((hw x).mdifferentiableAt (by simp)),(hφ _).deriv,map_smul,smul_apply,smul_eq_mul]
    dsimp [φ,w]
    exact le_of_eq (by ring)
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(Y.inducedSmoothRiemannianMetric D).toRiemannianMetric⟩
  have hn (x : S) : 0 ≤ g x := (mul_nonneg (Real.exp_pos _).le (mul_nonneg hk'.le
    (real_inner_self_nonneg (x := X x)))).trans (hl x)
  by_contra hne
  have hp : 0 < g p := (mul_pos (Real.exp_pos _) (mul_pos hk'
    (real_inner_self_pos.mpr hne))).trans_le (hl p)
  exact hi.not_gt (integral_pos_of_integrable_nonneg_ne_zero hc
    (Y.continuous_integrable_inducedArea D hc) hn hp.ne')

end JSPPenrose.BrayHalf.Surf
