import JSPPenrose.NormalCollarInverse

/-!
A smooth ambient cutoff equals one on a prescribed closed normal strip
and is supported in a larger open normal strip. Both regions are actual
images under the same collar map.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 100000

namespace JSPPenrose.NormalCollarData

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

def closedStrip (collar : OpenPartialHomeomorph (ℝ × S) M) (radius : ℝ) : Set M :=
  collar '' (Icc (-radius) radius ×ˢ (univ : Set S))

def openStrip (collar : OpenPartialHomeomorph (ℝ × S) M) (radius : ℝ) : Set M :=
  collar '' (Ioo (-radius) radius ×ˢ (univ : Set S))

omit [T2Space M] [SigmaCompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S] in
theorem closedStrip_isCompact
    (collar : OpenPartialHomeomorph (ℝ × S) M) (outerRadius radius : ℝ)
    (hsource : collar.source = Ioo (-outerRadius) outerRadius ×ˢ (univ : Set S))
    (hradius : radius < outerRadius) : IsCompact (closedStrip collar radius) := by
  apply (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
  apply collar.continuousOn.mono
  intro pair hpair
  rw [hsource]
  exact ⟨⟨lt_of_lt_of_le (neg_lt_neg hradius) hpair.1.1,
    hpair.1.2.trans_lt hradius⟩, hpair.2⟩

omit [T2Space M] [SigmaCompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S] in
theorem openStrip_isOpen
    (collar : OpenPartialHomeomorph (ℝ × S) M) (outerRadius radius : ℝ)
    (hsource : collar.source = Ioo (-outerRadius) outerRadius ×ˢ (univ : Set S))
    (hradius : radius ≤ outerRadius) : IsOpen (openStrip collar radius) := by
  apply collar.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_univ)
  intro pair hpair
  rw [hsource]
  exact ⟨⟨lt_of_le_of_lt (neg_le_neg hradius) hpair.1.1,
    hpair.1.2.trans_le hradius⟩, hpair.2⟩

omit [T2Space M] [SigmaCompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S] in
theorem mem_closedStrip_iff
    (collar : OpenPartialHomeomorph (ℝ × S) M) (outerRadius radius : ℝ)
    (hsource : collar.source = Ioo (-outerRadius) outerRadius ×ˢ (univ : Set S))
    (hradius : radius < outerRadius) (point : M) :
    point ∈ closedStrip collar radius ↔ point ∈ collar.target ∧
      (collar.symm point).1 ∈ Icc (-radius) radius := by
  constructor
  · rintro ⟨pair, hpair, rfl⟩
    have hpairSource : pair ∈ collar.source := by
      rw [hsource]
      exact ⟨⟨lt_of_lt_of_le (neg_lt_neg hradius) hpair.1.1,
        hpair.1.2.trans_lt hradius⟩, hpair.2⟩
    exact ⟨collar.map_source hpairSource, by rw [collar.left_inv hpairSource]; exact hpair.1⟩
  · rintro ⟨hpoint, htime⟩
    exact ⟨collar.symm point, ⟨htime, mem_univ _⟩, collar.right_inv hpoint⟩

omit [T2Space M] [SigmaCompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S] in
theorem mem_openStrip_iff
    (collar : OpenPartialHomeomorph (ℝ × S) M) (outerRadius radius : ℝ)
    (hsource : collar.source = Ioo (-outerRadius) outerRadius ×ˢ (univ : Set S))
    (hradius : radius ≤ outerRadius) (point : M) :
    point ∈ openStrip collar radius ↔ point ∈ collar.target ∧
      (collar.symm point).1 ∈ Ioo (-radius) radius := by
  constructor
  · rintro ⟨pair, hpair, rfl⟩
    have hpairSource : pair ∈ collar.source := by
      rw [hsource]
      exact ⟨⟨lt_of_le_of_lt (neg_le_neg hradius) hpair.1.1,
        hpair.1.2.trans_le hradius⟩, hpair.2⟩
    exact ⟨collar.map_source hpairSource, by rw [collar.left_inv hpairSource]; exact hpair.1⟩
  · rintro ⟨hpoint, htime⟩
    exact ⟨collar.symm point, ⟨htime, mem_univ _⟩, collar.right_inv hpoint⟩

omit [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S] in
theorem exists_strip_cutoff
    (collar : OpenPartialHomeomorph (ℝ × S) M) (outerRadius innerRadius radius : ℝ)
    (hsource : collar.source = Ioo (-outerRadius) outerRadius ×ˢ (univ : Set S))
    (hinner : innerRadius < radius) (hradius : radius < outerRadius) :
    ∃ cutoff : M → ℝ,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff ∧ HasCompactSupport cutoff ∧
      (∀ point, cutoff point ∈ Icc (0 : ℝ) 1) ∧
      EqOn cutoff (fun _ => 1) (closedStrip collar innerRadius) ∧
      tsupport cutoff ⊆ openStrip collar radius := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  have hclosed := closedStrip_isCompact collar outerRadius innerRadius hsource (hinner.trans hradius)
  have hopen := openStrip_isOpen collar outerRadius radius hsource hradius.le
  have hsubset : closedStrip collar innerRadius ⊆ openStrip collar radius := by
    rintro _ ⟨pair, hpair, rfl⟩
    exact ⟨pair, ⟨⟨lt_of_lt_of_le (neg_lt_neg hinner) hpair.1.1,
      hpair.1.2.trans_lt hinner⟩, hpair.2⟩, rfl⟩
  obtain ⟨container, hcontainer, hcore, hcontainerSubset⟩ := exists_compact_between hclosed hopen hsubset
  obtain ⟨cutoff, hone, hzero, hrange⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡∂ 3) hclosed.isClosed hcore (n := (⊤ : ℕ∞))
  have hsupportContainer : tsupport (cutoff : M → ℝ) ⊆ container := by
    apply hcontainer.isClosed.closure_subset_iff.mpr
    intro point hpoint
    by_contra houtside
    exact hpoint (hzero point houtside)
  refine ⟨cutoff, cutoff.contMDiff, hcontainer.of_isClosed_subset isClosed_closure hsupportContainer,
    hrange, ?_, hsupportContainer.trans hcontainerSubset⟩
  intro point hpoint
  exact hone.self_of_nhdsSet point hpoint

end

end JSPPenrose.NormalCollarData
