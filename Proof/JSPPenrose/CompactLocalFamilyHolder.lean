import JSPPenrose.CutChartGradientHolder

/-! A finite cover controls a whole family on a possibly nonclosed subset.
The constants and positive exponents may depend on the neighborhood, and
there is no lower bound on the radius of the coordinate neighborhoods. -/
noncomputable section
namespace JSPPenrose.ChartComparison
open Filter Metric Set
open scoped NNReal Topology
set_option maxHeartbeats 1300000

theorem compact_family_holder_of_local {ι E : Type*} [NormedAddCommGroup E]
    (K S : Set SpatialPoint) (compact : IsCompact K) (sub : S ⊆ K)
    (P : ι → Prop) (f : ι → SpatialPoint → E)
    (around : ∀ x ∈ K, ∃ W ∈ 𝓝 x, ∃ V ≥ (0:ℝ), ∃ C α : ℝ≥0, 0 < α ∧
      ∀ i, P i → (∀ u ∈ S ∩ W, ‖f i u‖ ≤ V) ∧ HolderOnWith C α (f i) (S ∩ W)) :
    ∃ C α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧ ∀ i, P i → HolderOnWith C α (f i) S := by
  classical
  choose W hW V hV C a ha bounds using (fun x : K => around x x.2)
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
  let A := insert (1 : ℝ≥0) (t.image a)
  have ne : A.Nonempty := Finset.insert_nonempty _ _
  let α : ℝ≥0 := A.min' ne
  have hα : 0 < α := by
    have mem := A.min'_mem ne
    change α ∈ insert (1 : ℝ≥0) (t.image a) at mem
    rcases Finset.mem_insert.mp mem with eq | other
    · exact eq ▸ zero_lt_one
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp other
      exact eq ▸ ha i
  have one : α ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have small (z : (t : Set K)) : α ≤ a z.val :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ z.property))
  let B := ∑ z ∈ t, (C z : ℝ)
  let R := ∑ z ∈ t, V z
  let D := min d 1
  have hD : 0 < D := lt_min hd zero_lt_one
  have power : 0 < D ^ (α : ℝ) := Real.rpow_pos_of_pos hD _
  let L := max B (2*R / D ^ (α : ℝ))
  have hL : 0 ≤ L := (Finset.sum_nonneg (s := t) (fun z _ => (C z).coe_nonneg)).trans
    (le_max_left _ _)
  refine ⟨L.toNNReal,α,hα,one,?_⟩
  intro i hi
  have bounded (u : SpatialPoint) (hu : u ∈ S) : ‖f i u‖ ≤ R := by
    obtain ⟨z,hit⟩ := pick u (sub hu)
    exact ((bounds z.val i hi).1 u ⟨hu,interior_subset (hit (mem_ball_self hd))⟩).trans
      (Finset.single_le_sum (fun a _ => hV a) z.property)
  apply CompactFlatHessian.holderOnWith_of_real_distance_bound L hL α
  intro u hu v hv
  rcases lt_or_ge (dist u v) D with near | far
  · obtain ⟨z,hit⟩ := pick u (sub hu)
    have bigger : (C z.val : ℝ) ≤ B :=
      Finset.single_le_sum (fun a _ => (C a).coe_nonneg) z.property
    have uW : u ∈ S ∩ W z.val := ⟨hu,interior_subset (hit (mem_ball_self hd))⟩
    have vW : v ∈ S ∩ W z.val :=
      ⟨hv,interior_subset (hit (mem_ball.mpr
        ((dist_comm v u).trans_lt (near.trans_le (min_le_left _ _)))))⟩
    exact ((bounds z.val i hi).2.dist_le uW vW).trans (mul_le_mul
      (bigger.trans (le_max_left _ _)) (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg
        (near.le.trans (min_le_right _ _)) α.coe_nonneg (by exact_mod_cast small z))
      (Real.rpow_nonneg dist_nonneg _) hL)
  · have osc := (dist_le_norm_add_norm (f i u) (f i v)).trans (add_le_add (bounded u hu) (bounded v hv))
    rw [← two_mul] at osc
    have le : 2 * R ≤ L * D ^ (α : ℝ) := (div_le_iff₀ power).mp (le_max_right _ _)
    exact osc.trans (le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hD.le far α.coe_nonneg) hL))

end JSPPenrose.ChartComparison
