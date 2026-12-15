module

public import JSPPenrose.LocalScalarC1Extension
public import JSPPenrose.IntrinsicProfileFiniteSource
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A C1 prescribed scalar on a closed truncation extends to a global C1 scalar. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_global_C1_extension_of_local [SigmaCompactSpace M]
    (region : Set M) (hclosed : IsClosed region) (function : M → ℝ)
    (hlocal : ∀ point ∈ region,
      ∃ neighborhood : Set M, IsOpen neighborhood ∧ point ∈ neighborhood ∧
        ∃ extension : M → ℝ,
          ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 extension neighborhood ∧
            EqOn extension function (neighborhood ∩ region)) :
    ∃ extension : M → ℝ,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 extension ∧ EqOn extension function region := by
  classical
  have hcover (point : M) : ∃ neighborhood : Set M, IsOpen neighborhood ∧ point ∈ neighborhood ∧
      ∃ extension : M → ℝ,
        ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 extension neighborhood ∧
          EqOn extension function (neighborhood ∩ region) := by
    by_cases hpoint : point ∈ region
    · exact hlocal point hpoint
    · refine ⟨regionᶜ, hclosed.isOpen_compl, hpoint, 0, contMDiffOn_const, ?_⟩
      intro other hother
      exact False.elim (hother.1 hother.2)
  choose neighborhood hopen hmember localExtension hregularity hagree using hcover
  obtain ⟨partition, hsubordinate⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓡∂ 3) isClosed_univ neighborhood hopen (fun point _ => mem_iUnion.mpr ⟨point, hmember point⟩)
  let extension := fun point => ∑ᶠ index, partition index point * localExtension index point
  have hglobal : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 extension := by
    convert! hsubordinate.contMDiff_finsum_smul hopen hregularity using 1
  refine ⟨extension, hglobal, ?_⟩
  intro point hpoint
  have hsum : extension point = ∑ᶠ index, partition index point * function point := by
    apply finsum_congr
    intro index
    by_cases hzero : partition index point = 0
    · simp only [hzero, zero_mul]
    · rw [hagree index ⟨hsubordinate index (subset_tsupport _ hzero), hpoint⟩]
  rw [hsum, ← finsum_mul, partition.sum_eq_one (mem_univ point), one_mul]

end

end JSPPenrose
