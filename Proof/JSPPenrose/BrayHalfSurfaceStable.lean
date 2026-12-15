import JSPPenrose.BrayHalfSurfaceExtend
import JSPPenrose.SurfaceStabilityLapse
import JSPPenrose.BrayHalfGaussConformal
import JSPPenrose.ConformalData

/-! A stable marginal surface under strict DEC has conformally positive Gauss curvature. -/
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
variable {Y : EmbeddedSurface M S} {D : SmoothInitialData M} {u : S → ℝ} {e : ℝ}

theorem log_positive (hu : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ u) (hp : ∀ p, 0 < u p)
    (he : 0 < e) (hl : ∀ p, Y.surfaceDriftOperator D (Y.gaussCurvature D) 0 u p = e * u p)
    (p : S) :
    0 < Y.gaussCurvature D p - Y.surfaceLaplacian D (Real.log ∘ u) p := by
  have h₀ : Y.surfaceDivergence D 0 p = 0 := by
    unfold surfaceDivergence
    rw [(Y.surfaceConnection D).zero]
    simp
  have hg : Y.surfaceGradient D (Real.log ∘ u) = Y.surfaceLogarithmicGradient D u :=
    funext fun x => Y.surfaceGradient_log D u x ((hu x).mdifferentiableAt (by simp)) (hp x).ne'
  rw [surfaceLaplacian,hg,Y.surfaceDivergence_logarithmicGradient D (hu p) (hp p).ne']
  have h := hl p
  simp only [surfaceDriftOperator,h₀,Pi.zero_apply,map_zero,zero_apply,mul_zero,
    add_zero,sub_zero] at h
  have hs : 0 < Y.gaussCurvature D p - (u p)⁻¹ * Y.surfaceLaplacian D u p := by
    have h₁ := hp p
    field_simp
    linarith only [h,mul_pos he h₁]
  linarith only [hs,mul_nonneg (inv_nonneg.mpr (sq_nonneg (u p)))
    (Y.surfaceGradient_energy_nonneg D u p)]

theorem stable_positive [T2Space M] [SigmaCompactSpace M] [T2Space S] [CompactSpace S]
    [PreconnectedSpace S] [Nonempty S] (N : Y.UnitNormalField D) (σ : HorizonSign)
    (hd : ∀ p, Real.sqrt (D.intrinsicMomentumNormSq (Y.map p)) < D.intrinsicEnergyDensity (Y.map p))
    (hu : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ u) (hp : ∀ p, 0 < u p)
    (hs : ∀ p, 0 ≤ Y.surfaceDriftOperator D (N.stabilityPotential σ)
      (N.signedStabilityDrift σ) u p) :
    ∃ G : SmoothInitialData M, ∀ p, 0 < Y.gaussCurvature G p := by
  obtain ⟨δ,hδ,_,v,_,e,_,hv,_,hv₁,_,he,_,hl,_⟩ :=
    N.exists_uniform_positive_lapse_of_stability_supersolution σ hd u hu
      (fun x => (hp x).le) ⟨Classical.arbitrary S,(hp _).ne'⟩ hs
  have hf := surface_log_contMDiff hv (fun x => (hv₁ x).ne')
  obtain ⟨g,hg,hg₁⟩ := extend_scalar Y hf
  let F : M → ℝ := fun x => Real.exp ((1/2)*g x)
  have hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ F :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hg)
  have hP (x) : 0 < F x := Real.exp_pos _
  let G := D.conformal F hF hP
  have hm (x) (v₁ v₂ : SurfaceTangent x) : Y.inducedMetric G x v₁ v₂ =
      Real.exp (2 * (Real.log ∘ v) x) * Y.inducedMetric D x v₁ v₂ := by
    change F (Y.map x)^4 * Y.inducedMetric D x v₁ v₂ = _
    unfold F
    rw [hg₁,← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  refine ⟨G,fun p => ?_⟩
  rw [Y.brayHalfGaussCurvature_conformal D G _ hf hm]
  exact mul_pos (Real.exp_pos _) (log_positive hv hv₁ (hδ.trans_le he) hl p)

end JSPPenrose.BrayHalf.Surf
