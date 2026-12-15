module

public import JSPPenrose.GlobalInitialData
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
Pointwise smoothness of finite-dimensional linear and bilinear families
can be verified on their evaluations, including in bundle trivializations.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

theorem contMDiffAt_clm_of_evaluations
    {E H N F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {family : N → F →L[ℝ] G} {point : N}
    (heval : ∀ vector, ContMDiffAt I 𝓘(ℝ, G) ∞ (fun other => family other vector) point) :
    ContMDiffAt I 𝓘(ℝ, F →L[ℝ] G) ∞ family point := by
  rw [contMDiffAt_iff_source]
  apply contMDiffWithinAt_iff_contDiffWithinAt.mpr
  apply contDiffWithinAt_clm_apply.mpr
  intro vector
  exact contMDiffWithinAt_iff_contDiffWithinAt.mp (contMDiffAt_iff_source.mp (heval vector))

theorem contMDiffAt_bilinear_of_evaluations
    {E H N F G K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {family : N → F →L[ℝ] G →L[ℝ] K} {point : N}
    (heval : ∀ first second, ContMDiffAt I 𝓘(ℝ, K) ∞ (fun other => family other first second) point) :
    ContMDiffAt I 𝓘(ℝ, F →L[ℝ] G →L[ℝ] K) ∞ family point := by
  apply contMDiffAt_clm_of_evaluations
  intro first
  exact contMDiffAt_clm_of_evaluations (heval first)

end

end JSPPenrose
