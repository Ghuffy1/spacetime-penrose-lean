module

public import JSPPenrose.LocalSmoothScalarExtension
public import JSPPenrose.LevelSetMeanCurvature

/-!
A prescribed smooth surface speed is realized by a compactly supported
ambient perturbation of a regular defining function. The perturbation
agrees locally with the speed times the defining-function gradient norm.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

theorem exists_ambient_perturbation_for_normal_speed (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (speed : S → ℝ) (hspeed : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ speed)
    (point : S) (hregular : mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0) :
    ∃ perturbation : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ perturbation ∧
      HasCompactSupport perturbation ∧ ∀ᶠ other in 𝓝 point,
        perturbation (surface.map other) /
          data.tangentNorm (surface.map other) (data.gradient function (surface.map other)) = speed other := by
  obtain ⟨speedExtension, hextension, hcompact, hagrees⟩ :=
    surface.exists_global_smooth_local_scalar_extension speed hspeed point
  let magnitude : M → ℝ := fun ambient => data.tangentNorm ambient (data.gradient function ambient)
  have hnonzero : magnitude (surface.map point) ≠ 0 := (data.gradient_norm_pos hregular).ne'
  have hnonzeroNear : ∀ᶠ ambient in 𝓝 (surface.map point), magnitude ambient ≠ 0 :=
    (data.gradientNorm_smoothAt (hfunction (surface.map point)) hregular).continuousAt.eventually_ne hnonzero
  obtain ⟨allowed, hallowedSubset, hallowedOpen, hallowedPoint⟩ := mem_nhds_iff.mp hnonzeroNear
  obtain ⟨bump, _htrue, hbump⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 3) (surface.map point)).mem_iff.mp
      (hallowedOpen.mem_nhds hallowedPoint)
  let perturbation : M → ℝ := fun ambient => bump ambient * speedExtension ambient * magnitude ambient
  have hperturbation : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ perturbation := by
    apply contMDiff_of_tsupport
    intro ambient hambient
    have hsupport : ambient ∈ tsupport bump :=
      tsupport_mul_subset_left (tsupport_mul_subset_left hambient)
    have hnorm : magnitude ambient ≠ 0 := hallowedSubset (hbump hsupport)
    have hregularAt : mvfderiv (I := 𝓡∂ 3) function ambient ≠ 0 := by
      intro hzero
      apply hnorm
      change data.tangentNorm ambient (data.gradient function ambient) = 0
      rw [show data.gradient function ambient = 0 from
        (data.gradient_eq_zero_iff function ambient).mpr hzero]
      exact data.tangentNorm_zero ambient
    exact (bump.contMDiffAt.mul hextension.contMDiffAt).mul
      (data.gradientNorm_smoothAt (hfunction ambient) hregularAt)
  have hcompactPerturbation : HasCompactSupport perturbation :=
    (bump.hasCompactSupport.mul_right).mul_right
  have hbumpOne := surface.smoothEmbedding.contMDiff.continuous.continuousAt.eventually bump.eventuallyEq_one
  have hregularSurface := surface.smoothEmbedding.contMDiff.continuous.continuousAt.eventually hnonzeroNear
  refine ⟨perturbation, hperturbation, hcompactPerturbation, ?_⟩
  filter_upwards [hagrees, hbumpOne, hregularSurface] with other hequal hone hnonzeroOther
  change (bump (surface.map other) * speedExtension (surface.map other) * magnitude (surface.map other)) /
    magnitude (surface.map other) = speed other
  rw [hone, Pi.one_apply, one_mul, hequal, mul_div_cancel_right₀ _ hnonzeroOther]

end

end JSPPenrose.EmbeddedSurface
