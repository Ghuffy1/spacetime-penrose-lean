import JSPPenrose.AMOuterSlopeLocal

/-! A compact set admits whole height strips avoiding all prescribed finite slopes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Chart
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {D : SmoothInitialData M} {u : M → ℝ} {p : M} {ν m : ℝ}
    {c : SmoothCoordinateChart M} {x : SpatialPoint}

variable {s T : Set M} {L K : ℝ}

def Steep (D : SmoothInitialData M) (u : M → ℝ) (T : Set M) (L a : ℝ) : Prop :=
  ∀ p ∈ T, |u p - a| ≤ 4 → L < D.jangWeight u p

theorem choose_strip {ι : Type*} [Fintype ι] {U : ι → Set M}
    (hcover : ∀ x ∈ T, ∃ i, x ∈ U i) (h : ∀ i, Moderate D u L K (U i)) (a : ℝ) :
    ∃ i : ℕ, i ≤ Fintype.card ι ∧ Steep D u T L (a + 10 * i) := by
  by_contra hh
  let J := Fin (Fintype.card ι + 1)
  have bad (i : J) : ∃ x ∈ T, |u x - (a + 10 * (i.val : ℝ))| ≤ 4 ∧ D.jangWeight u x ≤ L := by
    have hn : ¬ Steep D u T L (a + 10 * (i.val : ℝ)) := fun h => hh ⟨i.val,by omega,h⟩
    unfold Steep at hn
    push Not at hn
    exact hn
  choose f hf hheight hslope using bad
  choose j hj using fun i => hcover (f i) (hf i)
  have hij {k l : J} (hkl : j k = j l) : k.val ≤ l.val := by
    by_contra! hn
    have hn' : (l.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hn
    have hm := (h (j k) (f k) (hj k)).2 (hslope k) (f l) (hkl.symm ▸ hj l)
    linarith only [(abs_le.mp hm).1,(abs_le.mp (hheight k)).1,
      (abs_le.mp (hheight l)).2,hn']
  have hinj : Function.Injective j :=
    fun _ _ he => Fin.ext (le_antisymm (hij he) (hij he.symm))
  have hn := Fintype.card_le_of_injective j hinj
  simp [J] at hn

theorem DerivBound.mono (h : DerivBound D u p K) (hK : K ≤ L) :
    DerivBound D u p L :=
  ⟨h.lap.trans (mul_le_mul_of_nonneg_right hK (sq_nonneg _)),
    h.axial.trans (mul_le_mul_of_nonneg_right hK (by positivity))⟩

theorem Moderate.mono {U : Set M} {B : ℝ} (h : Moderate D u L K U) (hK : K ≤ B) :
    Moderate D u L B U := fun q hq => ⟨((h q hq).1.mono hK),(h q hq).2⟩

private theorem finite_min {ι : Type*} [Fintype ι] (f : ι → ℝ) (h : ∀ i, 0 < f i) :
    ∃ δ > (0:ℝ), ∀ i, δ ≤ f i := by
  classical
  let I := insert (1 : ℝ) (Finset.univ.image f)
  have hI : I.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨I.min' hI,?_,fun i => Finset.min'_le _ _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ i)))⟩
  have he := I.min'_mem hI
  rcases Finset.mem_insert.mp he with he|he
  · rw [he]
    exact one_pos
  · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
    rw [← hi]
    exact h i

variable [T2Space M] [SigmaCompactSpace M]

theorem compact_moderate (D : SmoothInitialData M) (N : ℝ)
    (hi : s ⊆ (𝓡∂ 3).interior M) (hT : IsCompact T) (ht : T ⊆ interior s) (hL : 0 < L) :
    ∃ δ > (0:ℝ), ∃ K ≥ (1:ℝ), ∃ ℓ : ℕ,
      ∀ (u : M → ℝ) (ν m : ℝ), Viscous D s N u ν m → ν ≤ m ^ 5 → m ≤ δ →
        (∀ p ∈ T, DerivBound D u p K) ∧
        ∀ a : ℝ, ∃ i : ℕ, i ≤ ℓ ∧ Steep D u T L (a + 10 * i) := by
  classical
  choose U hU hmem δ hδ K H using fun p : T => local_moderate D N hi (ht p.2) hL
  obtain ⟨t,hcov⟩ := hT.elim_finite_subcover U hU (by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hmem ⟨p,hp⟩⟩)
  have hcov' (x : M) (hx : x ∈ T) : ∃ i : t, x ∈ U i.1 := by
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (hcov hx)
    exact ⟨⟨i,hi⟩,h⟩
  obtain ⟨r,hr,hr'⟩ := finite_min (fun i : t => δ i.1) (fun _ => hδ _)
  obtain ⟨C,hC⟩ := (Set.finite_range (fun i : t => K i.1)).bddAbove
  refine ⟨r,hr,max 1 C,le_max_left _ _,Fintype.card t,?_⟩
  intro u ν m h hv hm
  have h' (i : t) : Moderate D u L (max 1 C) (U i.1) :=
    (H i.1 u ν m h hv (hm.trans (hr' i))).mono ((hC ⟨i,rfl⟩).trans (le_max_right _ _))
  refine ⟨?_,choose_strip (U := fun i : t => U i.1) hcov' h'⟩
  intro x hx
  obtain ⟨i,hi⟩ := hcov' x hx
  exact (h' i x hi).1

end JSPPenrose.AMOuter.Chart
