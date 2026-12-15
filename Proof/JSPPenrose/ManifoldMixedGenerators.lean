module

public import JSPPenrose.CompactAnalyticPartition
public import JSPPenrose.CoordinateTruncationExhaustion

/-!
Smooth functions with support in a relatively open truncation impose the
artificial Dirichlet condition and permit nonzero values on the physical
manifold boundary. A finite smooth partition reconstructs these actual
functions exactly, and every localized factor retains the same boundary
vanishing condition.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Filter Manifold Set
open scoped BigOperators Topology Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def smoothGenerators (domain : Set M) : Submodule ℝ (M → ℝ) where
  carrier := {function | ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function ∧ tsupport function ⊆ domain}
  zero_mem' := ⟨contMDiff_const, by simp⟩
  add_mem' := by
    intro first second hfirst hsecond
    refine ⟨hfirst.1.add hsecond.1, ?_⟩
    exact (tsupport_add first second).trans (union_subset hfirst.2 hsecond.2)
  smul_mem' := by
    intro scalar function hfunction
    refine ⟨?_, (tsupport_smul_subset_right (fun _ => scalar) function).trans hfunction.2⟩
    change ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun point => scalar * function point)
    exact contMDiff_const.mul hfunction.1

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem generator_zero_near_artificial_boundary {domain : Set M}
    (function : smoothGenerators domain) {point : M} (hpoint : point ∉ domain) :
    (function : M → ℝ) =ᶠ[𝓝 point] 0 := by
  exact notMem_tsupport_iff_eventuallyEq.mp (fun hsupport => hpoint (function.property.2 hsupport))

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem generator_compact_support [T2Space M]
    {domain : Set M} (hcompact : IsCompact (closure domain))
    (function : smoothGenerators domain) : HasCompactSupport (function : M → ℝ) :=
  hcompact.of_isClosed_subset (isClosed_tsupport _) (function.property.2.trans subset_closure)

def localizedGenerator {domain compact : Set M} {index : Type*}
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (i : index) (function : smoothGenerators domain) : smoothGenerators domain :=
  ⟨fun point => partition i point * (function : M → ℝ) point,
    (partition i).contMDiff.mul function.property.1,
    tsupport_mul_subset_right.trans function.property.2⟩

theorem localizedGenerator_support {domain compact : Set M} {index : Type*}
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (i : index) (function : smoothGenerators domain) :
    tsupport (localizedGenerator partition i function : M → ℝ) ⊆ tsupport (partition i) :=
  tsupport_mul_subset_left

theorem sum_localizedGenerator {domain compact : Set M} {index : Type*} [Fintype index]
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (hdomain : domain ⊆ compact) (function : smoothGenerators domain) :
    (∑ i, (localizedGenerator partition i function : M → ℝ)) = function := by
  funext point
  simp only [Finset.sum_apply]
  by_cases hpoint : point ∈ compact
  · have hsum : ∑ i, partition i point = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using partition.sum_eq_one hpoint
    change ∑ i, partition i point * (function : M → ℝ) point = (function : M → ℝ) point
    rw [← Finset.sum_mul, hsum, one_mul]
  · have hzero : (function : M → ℝ) point = 0 := image_eq_zero_of_notMem_tsupport
      (fun hsupport => hpoint (hdomain (function.property.2 hsupport)))
    simp only [localizedGenerator, hzero, mul_zero, Finset.sum_const_zero]

theorem generator_on_truncation_compact [T2Space M] [ConnectedSpace M]
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    {radius : ℝ} (hradius : endChart.radius ≤ radius)
    (function : smoothGenerators (interior (endChart.outerTail radius)ᶜ)) :
    HasCompactSupport (function : M → ℝ) := by
  have hcompact := endChart.isCompact_compl_outerTail data hdecay hcore hradius
  exact hcompact.of_isClosed_subset (isClosed_tsupport _)
    (function.property.2.trans interior_subset)

theorem exists_generator_one_at_boundary [T2Space M]
    {domain : Set M} (hopen : IsOpen domain) (point : BoundaryPoint M)
    (hpoint : point.val ∈ domain) :
    ∃ function : smoothGenerators domain, (function : M → ℝ) point.val = 1 := by
  obtain ⟨bump, _htrue, hsupport⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 3) point.val).mem_iff.mp
      (hopen.mem_nhds hpoint)
  exact ⟨⟨bump, bump.contMDiff, hsupport⟩, bump.eq_one⟩

end

end JSPPenrose.ManifoldMixedGraph
