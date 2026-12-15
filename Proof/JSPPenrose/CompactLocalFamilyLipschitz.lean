import CompactChartChanges

/-! A common local modulus on a compact set gives one Lipschitz constant
for the entire family when its oscillation on the set is bounded. -/
noncomputable section

namespace JSPPenrose.ChartComparison
open Set Metric Filter
open scoped Topology

theorem compact_family_lipschitz_of_local {ι E : Type*} [PseudoMetricSpace E]
    (K : Set E) (compact : IsCompact K) (P : ι → Prop) (f : ι → E → ℝ)
    (V : ℝ) (values : ∀ i, P i → ∀ x ∈ K, |f i x| ≤ V)
    (around : ∀ x ∈ K, ∃ W ∈ 𝓝 x, ∃ L ≥ (0:ℝ), ∀ i, P i →
      ∀ u ∈ K, u ∈ W → ∀ v ∈ K, v ∈ W → |f i u - f i v| ≤ L * dist u v) :
    ∃ B ≥ (0:ℝ), ∀ i, P i → ∀ u ∈ K, ∀ v ∈ K, |f i u - f i v| ≤ B * dist u v := by
  classical
  choose W hW L hL bounds using (fun x : K => around x x.2)
  let U (x : K) := interior (W x)
  obtain ⟨t,cover⟩ := compact.elim_finite_subcover U (fun _ => isOpen_interior) (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hW ⟨x,hx⟩)⟩)
  have cover' : K ⊆ ⋃ h : (t : Set K), U h.val := by
    intro x hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp (cover hx)
    obtain ⟨mem,hit⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨⟨z,mem⟩,hit⟩
  obtain ⟨d,hd,pick⟩ := lebesgue_number_lemma_of_metric compact
    (fun (_ : (t : Set K)) => isOpen_interior) cover'
  let B := ∑ z ∈ t, L z
  have hB : 0 ≤ B := Finset.sum_nonneg (fun z _ => hL z)
  refine ⟨max B (2*V/d),hB.trans (le_max_left _ _),?_⟩
  intro i hi u hu v hv
  rcases lt_or_ge (dist u v) d with near | far
  · obtain ⟨z,hit⟩ := pick u hu
    have bigger : L z.val ≤ B := Finset.single_le_sum (fun a _ => hL a) z.property
    exact (bounds z.val i hi u hu (interior_subset (hit (mem_ball_self hd))) v hv
      (interior_subset (hit (mem_ball.mpr ((dist_comm v u).trans_lt near))))).trans
        (mul_le_mul_of_nonneg_right (bigger.trans (le_max_left _ _)) dist_nonneg)
  · have osc := (abs_sub _ _).trans (add_le_add (values i hi u hu) (values i hi v hv))
    rw [← two_mul] at osc
    have le : 2 * V ≤ max B (2*V/d) * d := (div_le_iff₀ hd).mp (le_max_right _ _)
    exact osc.trans (le.trans (mul_le_mul_of_nonneg_left far (hB.trans (le_max_left _ _))))

end JSPPenrose.ChartComparison
