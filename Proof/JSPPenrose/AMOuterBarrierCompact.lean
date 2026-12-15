import JSPPenrose.AMOuterBarrierContact

/-! A compact region can be assigned a uniformly negative capillary height by forcing only in a prescribed neighborhood. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Gradient
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {D : SmoothInitialData M} {u f g χ : M → ℝ} {p : M} {ν m : ℝ}
    {c : SmoothCoordinateChart M}
open SmoothInitialData

variable [T2Space M] [SigmaCompactSpace M]
variable {T U : Set M}

theorem finite_positive_lower {ι : Type*} [Fintype ι] (f : ι → ℝ) (h : ∀ i, 0 < f i) :
    ∃ δ > (0:ℝ), ∀ i, δ ≤ f i := by
  classical
  let S := insert (1 : ℝ) (Finset.univ.image f)
  have hS : S.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨S.min' hS,?_,fun i => Finset.min'_le _ _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ i)))⟩
  rcases Finset.mem_insert.mp (S.min'_mem hS) with he|he
  · rw [he]
    exact one_pos
  · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
    rw [← hi]
    exact h i

theorem compact_barrier (D : SmoothInitialData M)
    (hT : IsCompact T) (hU : IsOpen U) (htu : T ⊆ U) (hi : U ⊆ (𝓡∂ 3).interior M) :
    ∃ A > (0:ℝ), ∃ δ > (0:ℝ),
      ∀ (u : M → ℝ) (ν m : ℝ), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u →
        0 ≤ ν → 0 < m → m ≤ δ →
        (∀ z ∈ U, ν * D.jangWeight u z ^ 3 ≤ 1) →
        (∀ z ∈ U, ForcedAbove D u ν m A z) →
        ∀ p ∈ T, m * u p ≤ -1 := by
  classical
  choose S hS χ hχ hmem hpos using fun p : T => chart_test D (hi (htu p.2)) hU (htu p.2)
  choose A hA H using fun p : T => (hχ p).barrier ((hS p).trans hi)
  let V : T → Set M := fun q => interior (S q) ∩ {z | χ q q / 2 < χ q z}
  have hopen (q : T) : IsOpen (V q) :=
    isOpen_interior.inter (isOpen_lt continuous_const (hχ q).smooth.continuous)
  obtain ⟨t,hcov⟩ := hT.elim_finite_subcover V hopen (by
    intro p hp
    let i : T := ⟨p,hp⟩
    exact mem_iUnion.mpr ⟨i,(hχ i).inside p (hmem i) (hpos i),half_lt_self (hpos i)⟩)
  obtain ⟨d,hd,hd'⟩ := finite_positive_lower (fun i : t => χ i.1 i.1 / 2)
    (fun i => half_pos (hpos i.1))
  obtain ⟨B,hB⟩ := (Set.finite_range (fun i : t => A i.1)).bddAbove
  refine ⟨max 1 B,lt_max_of_lt_left one_pos,d,hd,?_⟩
  intro u ν m hu hν hm hmd hv hf p hp
  obtain ⟨i,hi',hh⟩ := mem_iUnion₂.mp (hcov hp)
  have hiB : A i ≤ max 1 B := (hB ⟨⟨i,hi'⟩,rfl⟩).trans (le_max_right _ _)
  refine H i u ν m hu hν hm (fun z hz => hv z (hS i hz)) ?_ p (interior_subset hh.1)
    (hmd.trans ((hd' ⟨i,hi'⟩).trans hh.2.le))
  intro z hz
  exact (mul_le_mul_of_nonneg_right (add_le_add_left hiB _) (D.jangWeight_pos u z).le).trans
    (hf z (hS i hz))

end JSPPenrose.AMOuter.Gradient
