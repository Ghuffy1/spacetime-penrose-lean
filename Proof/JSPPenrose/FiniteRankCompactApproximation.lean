module

public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Finite-dimensional continuous approximations of compact subsets of a real normed space. -/

@[expose] public section

namespace JSPPenrose.NormedFixedPoint

noncomputable section

open Filter Metric Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_finiteDimensional_compact_approximation
    (compact : Set E) (hcompact : IsCompact compact)
    (radius : ℝ) (hbound : ∀ point ∈ compact, ‖point‖ ≤ radius)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ subspace : Submodule ℝ E, ∃ hfinite : FiniteDimensional ℝ subspace,
      ∃ approximation : C(compact, subspace), ∀ point : compact,
        dist (approximation point : E) (point : E) < epsilon ∧
          ‖(approximation point : E)‖ ≤ radius := by
  classical
  letI : CompactSpace compact := isCompact_iff_compactSpace.mp hcompact
  obtain ⟨centers, hcenters, hfinite, hcover⟩ :=
    Metric.finite_approx_of_totallyBounded hcompact.totallyBounded epsilon hepsilon
  let subspace := Submodule.span ℝ centers
  letI : FiniteDimensional ℝ subspace := FiniteDimensional.span_of_finite ℝ hfinite
  let target (point : compact) : Set subspace :=
    closedBall (0 : subspace) radius ∩ subspace.subtype ⁻¹' ball (point : E) epsilon
  have hconvex (point : compact) : Convex ℝ (target point) :=
    (convex_closedBall (0 : subspace) radius).inter
      ((convex_ball (point : E) epsilon).linear_preimage subspace.subtype)
  have hlocal (point : compact) :
      ∃ center : subspace, ∀ᶠ other : compact in 𝓝 point, center ∈ target other := by
    obtain ⟨center, hcenter, hclose⟩ := mem_iUnion₂.mp (hcover point.property)
    let centerIn : subspace := ⟨center, Submodule.subset_span hcenter⟩
    have hcenterBound : centerIn ∈ closedBall (0 : subspace) radius := by
      apply mem_closedBall_zero_iff.mpr
      exact hbound center (hcenters hcenter)
    have hclosePoint : dist center (point : E) < epsilon := by
      simpa only [mem_ball, dist_comm] using hclose
    have hcontinuous : Continuous (fun other : compact => dist center (other : E)) :=
      continuous_const.dist continuous_subtype_val
    refine ⟨centerIn, ?_⟩
    filter_upwards [(hcontinuous.tendsto point).eventually (gt_mem_nhds hclosePoint)]
      with other hother
    exact ⟨hcenterBound, hother⟩
  obtain ⟨approximation, happroximation⟩ :=
    exists_continuous_forall_mem_convex_of_local_const hconvex hlocal
  refine ⟨subspace, inferInstance, approximation, ?_⟩
  intro point
  have hpoint := happroximation point
  exact ⟨hpoint.2, mem_closedBall_zero_iff.mp hpoint.1⟩

end

end JSPPenrose.NormedFixedPoint
