import JSPPenrose.CollarMomentumProfiles
import JSPPenrose.SurfaceLapseBounds

/-!
Uniform compact-surface bounds for the fixed data in the collar momentum.
The bound is chosen before the scale, early transition length, correction
height, and terminal regularizer.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

def surfaceFieldSize (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (point : S) : ℝ :=
  Real.sqrt (surface.inducedMetric data point (field point) (field point))

theorem surfaceFieldSize_eq_norm (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (point : S) :
    let : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    surfaceFieldSize surface data field point = ‖field point‖ := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  exact (norm_eq_sqrt_real_inner (field point)).symm

theorem surfaceFieldSize_continuous (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point))) :
    Continuous (surfaceFieldSize surface data field) := by
  have hsmooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun point => surface.inducedMetric data point (field point) (field point)) :=
    fun point => surface.contMDiffAt_inducedMetric_apply data hfield.contMDiffAt hfield.contMDiffAt
  exact Real.continuous_sqrt.comp hsmooth.continuous

theorem exists_collar_momentum_data_bound [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ) (terminal : ℝ)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point) :
    ∃ bound : ℝ, 1 ≤ bound ∧ |terminal| ≤ bound ∧
      (∀ time ∈ Icc (0 : ℝ) 1, |deriv CollarConstraint.driftCutoff time| ≤ bound) ∧
      (∀ point : S, |initial point| ≤ bound ∧
        |surface.surfaceDivergence data field point| ≤ bound ∧
        surfaceFieldSize surface data field point ≤ bound ∧
        surfaceFieldSize surface data (surface.surfaceGradient data initial) point ≤ bound ∧
        surfaceFieldSize surface data (surface.surfaceLogarithmicGradient data first) point ≤ bound ∧
        surfaceFieldSize surface data (surface.surfaceLogarithmicGradient data second) point ≤ bound) ∧
      ∀ parameter ∈ Icc (0 : ℝ) 1, ∀ point : S,
        bound⁻¹ ≤ logLapseInterpolation first second parameter point ∧
        logLapseInterpolation first second parameter point ≤ bound := by
  have hdivergence : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (surface.surfaceDivergence data field) :=
    fun point => surface.surfaceDivergence_smoothAt data hfield.contMDiffAt
  have hgradient : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (surface.surfaceGradient data initial point)) :=
    fun point => surface.surfaceGradient_smoothAt data hinitial.contMDiffAt
  have hlogFirst : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (surface.surfaceLogarithmicGradient data first point)) :=
    fun point => surface.surfaceLogarithmicGradient_smoothAt data hfirst.contMDiffAt (hfirstPositive point).ne'
  have hlogSecond : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (surface.surfaceLogarithmicGradient data second point)) :=
    fun point => surface.surfaceLogarithmicGradient_smoothAt data hsecond.contMDiffAt (hsecondPositive point).ne'
  let envelope : S → ℝ := fun point => |initial point| +
    |surface.surfaceDivergence data field point| + surfaceFieldSize surface data field point +
    surfaceFieldSize surface data (surface.surfaceGradient data initial) point +
    surfaceFieldSize surface data (surface.surfaceLogarithmicGradient data first) point +
    surfaceFieldSize surface data (surface.surfaceLogarithmicGradient data second) point
  have henvelope : Continuous envelope :=
    ((((hinitial.continuous.abs.add hdivergence.continuous.abs).add
      (surfaceFieldSize_continuous surface data field hfield)).add
      (surfaceFieldSize_continuous surface data _ hgradient)).add
      (surfaceFieldSize_continuous surface data _ hlogFirst)).add
      (surfaceFieldSize_continuous surface data _ hlogSecond)
  obtain ⟨raw, hraw⟩ := isCompact_univ.bddAbove_image henvelope.continuousOn
  obtain ⟨cutoffBound, hcutoffBound⟩ := isCompact_Icc.bddAbove_image
    (CollarConstraint.driftCutoff_smooth.continuous_deriv (by simp)).abs.continuousOn
  obtain ⟨lower, upper, hlower, hupper, hlapse⟩ :=
    exists_uniform_logLapse_bounds hfirst hsecond hfirstPositive hsecondPositive
  let bound := 1 + |terminal| + |raw| + |cutoffBound| + lower⁻¹ + upper
  have hlowerInv : 0 < lower⁻¹ := inv_pos.mpr hlower
  have hone : 1 ≤ bound := by
    dsimp only [bound]
    linarith only [abs_nonneg terminal, abs_nonneg raw, abs_nonneg cutoffBound, hlowerInv, hupper]
  have hrawBound : raw ≤ bound := by
    dsimp only [bound]
    linarith only [le_abs_self raw, abs_nonneg terminal, abs_nonneg cutoffBound, hlowerInv, hupper]
  have hlowerBound : lower⁻¹ ≤ bound := by
    dsimp only [bound]
    linarith only [abs_nonneg terminal, abs_nonneg raw, abs_nonneg cutoffBound, hupper]
  have hboundPositive : 0 < bound := lt_of_lt_of_le zero_lt_one hone
  refine ⟨bound, hone, ?_, ?_, ?_, ?_⟩
  · dsimp only [bound]
    linarith only [abs_nonneg raw, abs_nonneg cutoffBound, hlowerInv, hupper]
  · intro time htime
    have h := hcutoffBound (mem_image_of_mem (fun time => |deriv CollarConstraint.driftCutoff time|) htime)
    have hcutoffAbs := le_abs_self cutoffBound
    dsimp only [bound]
    linarith only [h, hcutoffAbs, abs_nonneg terminal, abs_nonneg raw, hlowerInv, hupper]
  · intro point
    have h := (hraw (mem_image_of_mem envelope (mem_univ point))).trans hrawBound
    have hf := Real.sqrt_nonneg (surface.inducedMetric data point (field point) (field point))
    have ha := Real.sqrt_nonneg (surface.inducedMetric data point
      (surface.surfaceGradient data initial point) (surface.surfaceGradient data initial point))
    have hfirstSize := Real.sqrt_nonneg (surface.inducedMetric data point
      (surface.surfaceLogarithmicGradient data first point) (surface.surfaceLogarithmicGradient data first point))
    have hsecondSize := Real.sqrt_nonneg (surface.inducedMetric data point
      (surface.surfaceLogarithmicGradient data second point) (surface.surfaceLogarithmicGradient data second point))
    dsimp only [envelope, surfaceFieldSize] at h ⊢
    exact ⟨by linarith only [h, abs_nonneg (surface.surfaceDivergence data field point), hf, ha, hfirstSize, hsecondSize],
      by linarith only [h, abs_nonneg (initial point), hf, ha, hfirstSize, hsecondSize],
      by linarith only [h, abs_nonneg (initial point), abs_nonneg (surface.surfaceDivergence data field point), ha, hfirstSize, hsecondSize],
      by linarith only [h, abs_nonneg (initial point), abs_nonneg (surface.surfaceDivergence data field point), hf, hfirstSize, hsecondSize],
      by linarith only [h, abs_nonneg (initial point), abs_nonneg (surface.surfaceDivergence data field point), hf, ha, hsecondSize],
      by linarith only [h, abs_nonneg (initial point), abs_nonneg (surface.surfaceDivergence data field point), hf, ha, hfirstSize]⟩
  · intro parameter hparameter point
    refine ⟨?_, ?_⟩
    · have hinverse : bound⁻¹ ≤ lower :=
        (inv_le_comm₀ hboundPositive hlower).mpr hlowerBound
      exact hinverse.trans (hlapse parameter hparameter point).1
    · have h := (hlapse parameter hparameter point).2
      dsimp only [bound]
      linarith only [h, abs_nonneg terminal, abs_nonneg raw, abs_nonneg cutoffBound, hlowerInv]

end

end JSPPenrose.EmbeddedSurface
