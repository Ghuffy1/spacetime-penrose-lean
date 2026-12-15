module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
A smooth local inverse whose entire source stays in the given smooth
domain. Both directions are smooth on the resulting open neighborhoods.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter Set Topology
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_smooth_local_inverse {map : E → F} {domain : Set E} {point : E}
    (hdomain : IsOpen domain) (hsmooth : ContDiffOn ℝ ∞ map domain) (hpoint : point ∈ domain)
    (linear : E ≃L[ℝ] F) (hderivative : HasFDerivAt map (linear : E →L[ℝ] F) point) :
    ∃ chart : OpenPartialHomeomorph E F,
      point ∈ chart.source ∧ chart.source ⊆ domain ∧ (chart : E → F) = map ∧
      ContDiffOn ℝ ∞ chart chart.source ∧ ContDiffOn ℝ ∞ chart.symm chart.target := by
  have hsmoothAt : ContDiffAt ℝ ∞ map point :=
    (hsmooth point hpoint).contDiffAt (hdomain.mem_nhds hpoint)
  have hcontinuous : ContinuousAt (fderiv ℝ map) point :=
    (hsmooth.continuousOn_fderiv_of_isOpen hdomain (by simp)).continuousAt
      (hdomain.mem_nhds hpoint)
  have hinvertible : (fderiv ℝ map point).IsInvertible := by
    rw [hderivative.fderiv]
    exact ⟨linear, rfl⟩
  have hnear : ∀ᶠ other in 𝓝 point, (fderiv ℝ map other).IsInvertible :=
    hcontinuous.tendsto.eventually hinvertible.eventually_nhds
  obtain ⟨neighborhood, hsubset, hopen, hmem⟩ :=
    mem_nhds_iff.mp (inter_mem (hdomain.mem_nhds hpoint) hnear)
  let original := hsmoothAt.toOpenPartialHomeomorph map hderivative (by simp)
  let chart := original.restrOpen neighborhood hopen
  have hchart : (chart : E → F) = map := rfl
  have hsource : chart.source ⊆ domain := fun _ hother => (hsubset hother.2).1
  refine ⟨chart, ⟨hsmoothAt.mem_toOpenPartialHomeomorph_source hderivative (by simp), hmem⟩,
    hsource, hchart, ?_, ?_⟩
  · rw [hchart]
    exact hsmooth.mono hsource
  · intro other hother
    have hpreimage : chart.symm other ∈ chart.source := chart.map_target hother
    obtain ⟨inverseLinear, hequal⟩ := (hsubset hpreimage.2).2
    have hlocalSmooth : ContDiffAt ℝ ∞ map (chart.symm other) :=
      (hsmooth _ (hsource hpreimage)).contDiffAt (hdomain.mem_nhds (hsource hpreimage))
    have hlocalDerivative : HasFDerivAt chart (inverseLinear : E →L[ℝ] F) (chart.symm other) := by
      rw [hchart, hequal]
      exact (hlocalSmooth.differentiableAt (by simp)).hasFDerivAt
    apply (chart.contDiffAt_symm hother hlocalDerivative ?_).contDiffWithinAt
    rwa [hchart]

end

end JSPPenrose
