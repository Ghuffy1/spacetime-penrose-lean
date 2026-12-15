module

public import JSPPenrose.SurfaceLogLapseInterpolation
public import Mathlib.Topology.Order.Compact

/-!
Uniform positive bounds for the actual logarithmic lapse interpolation
on the compact parameter interval times a compact surface.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S]

theorem exists_uniform_logLapse_bounds {first second : S → ℝ}
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hfirstPositive : ∀ point, 0 < first point)
    (hsecondPositive : ∀ point, 0 < second point) :
    ∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧
      ∀ parameter ∈ Icc (0 : ℝ) 1, ∀ point,
        lower ≤ logLapseInterpolation first second parameter point ∧
        logLapseInterpolation first second parameter point ≤ upper := by
  let family : ℝ × S → ℝ :=
    fun pair => logLapseInterpolation first second pair.1 pair.2
  have hcontinuous : Continuous family :=
    (logLapseInterpolation_joint_contMDiff hfirst hsecond hfirstPositive hsecondPositive).continuous
  have hcompact : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set S)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨lower, hlower, hlowerBound⟩ := hcompact.exists_forall_le' hcontinuous.continuousOn
    (fun pair _ => logLapseInterpolation_positive first second pair.1 pair.2)
  obtain ⟨upper, hupperBound⟩ := hcompact.bddAbove_image hcontinuous.continuousOn
  refine ⟨lower, max upper 1, hlower, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro parameter hparameter point
  have hpair : (parameter, point) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set S) :=
    ⟨hparameter, mem_univ point⟩
  exact ⟨hlowerBound (parameter, point) hpair,
    (hupperBound (mem_image_of_mem family hpair)).trans (le_max_left _ _)⟩

theorem scaled_logLapse_bounds {first second : S → ℝ}
    {lower upper scale parameter : ℝ} (hscale : 0 ≤ scale)
    (hbounds : ∀ parameter ∈ Icc (0 : ℝ) 1, ∀ point,
      lower ≤ logLapseInterpolation first second parameter point ∧
      logLapseInterpolation first second parameter point ≤ upper)
    (hparameter : parameter ∈ Icc (0 : ℝ) 1) (point : S) :
    scale * lower ≤ scale * logLapseInterpolation first second parameter point ∧
      scale * logLapseInterpolation first second parameter point ≤ scale * upper :=
  ⟨mul_le_mul_of_nonneg_left (hbounds parameter hparameter point).1 hscale,
    mul_le_mul_of_nonneg_left (hbounds parameter hparameter point).2 hscale⟩

end

end JSPPenrose.EmbeddedSurface
