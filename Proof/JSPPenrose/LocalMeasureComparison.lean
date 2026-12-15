module

public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
Local comparison of measures on a Lindelöf set. A countable disjoint refinement
globalizes the comparison, including for sets with infinite measure.
-/

@[expose] public section

namespace JSPPenrose.GeometricMeasure

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Inequalities on every measurable subset of suitable neighborhoods glue on a Lindelöf set. -/
theorem measure_le_of_locally_le (μ ν : Measure X) {s : Set X}
    (hs : MeasurableSet s) (hL : IsLindelof s)
    (hlocal : ∀ x ∈ s, ∃ u ∈ 𝓝 x,
      ∀ t, MeasurableSet t → t ⊆ u → μ t ≤ ν t) :
    μ s ≤ ν s := by
  classical
  by_cases hsne : s.Nonempty
  · obtain ⟨x, hx⟩ := hsne
    let : Nonempty s := ⟨⟨x, hx⟩⟩
    choose U hU hbound using fun x : s => hlocal x x.property
    obtain ⟨index, hcover⟩ := hL.indexed_countable_subcover
      (fun x : s => interior (U x)) (fun _ => isOpen_interior) (by
        intro y hy
        exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.mpr (hU ⟨y, hy⟩)⟩)
    let cover : ℕ → Set X := fun n => interior (U (index n))
    let piece : ℕ → Set X := fun n => s ∩ disjointed cover n
    have hpiece : ∀ n, MeasurableSet (piece n) :=
      fun n => hs.inter (MeasurableSet.disjointed (fun _ => isOpen_interior.measurableSet) n)
    have hdisjoint : Pairwise (Disjoint on piece) :=
      (disjoint_disjointed cover).mono fun _ _ => Disjoint.mono inter_subset_right inter_subset_right
    have hunion : (⋃ n, piece n) = s := by
      rw [show (⋃ n, piece n) = s ∩ ⋃ n, disjointed cover n from (inter_iUnion s _).symm,
        iUnion_disjointed, inter_eq_left]
      exact hcover
    rw [← hunion, measure_iUnion hdisjoint hpiece, measure_iUnion hdisjoint hpiece]
    exact tsum_le_tsum fun n => hbound (index n) (piece n) (hpiece n)
      ((inter_subset_right.trans (disjointed_subset cover n)).trans interior_subset)
  · simp [Set.not_nonempty_iff_eq_empty.mp hsne]

/-- Uniform local errors tending to one give equality, including infinite measure sets. -/
theorem measure_eq_of_locally_arbitrarily_close (μ ν : Measure X) {s : Set X}
    (hs : MeasurableSet s) (hL : IsLindelof s) (exponent : ℕ)
    (hlocal : ∀ factor : ℝ≥0, 1 < factor → ∀ x ∈ s, ∃ u ∈ 𝓝 x,
      ∀ t, MeasurableSet t → t ⊆ u →
        μ t ≤ (factor : ℝ≥0∞) ^ exponent * ν t ∧
        ν t ≤ (factor : ℝ≥0∞) ^ exponent * μ t) :
    μ s = ν s := by
  have hbound : ∀ factor : ℝ≥0, 1 < factor →
      μ s ≤ (factor : ℝ≥0∞) ^ exponent * ν s ∧
      ν s ≤ (factor : ℝ≥0∞) ^ exponent * μ s := by
    intro factor hfactor
    constructor
    · have h := measure_le_of_locally_le μ ((factor : ℝ≥0∞) ^ exponent • ν) hs hL (by
        intro x hx
        obtain ⟨u, hu, h⟩ := hlocal factor hfactor x hx
        exact ⟨u, hu, fun t ht htu => by simpa using (h t ht htu).1⟩)
      simpa using h
    · have h := measure_le_of_locally_le ν ((factor : ℝ≥0∞) ^ exponent • μ) hs hL (by
        intro x hx
        obtain ⟨u, hu, h⟩ := hlocal factor hfactor x hx
        exact ⟨u, hu, fun t ht htu => by simpa using (h t ht htu).2⟩)
      simpa using h
  have hlimit : ∀ a b : ℝ≥0∞,
      (∀ factor : ℝ≥0, 1 < factor → a ≤ (factor : ℝ≥0∞) ^ exponent * b) → a ≤ b := by
    intro a b h
    by_cases hb : b = ∞
    · simp [hb]
    have ht : Tendsto (fun factor : ℝ≥0 => (factor : ℝ≥0∞) ^ exponent * b)
        (𝓝[>] 1) (𝓝 b) := by
      simpa only [Function.comp_def, ENNReal.coe_one, one_pow, one_mul] using
        ((ENNReal.continuous_mul_const hb).comp
        (ENNReal.continuous_pow exponent |>.comp ENNReal.continuous_coe)).tendsto 1
        |>.mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with factor hfactor
    exact h factor hfactor
  exact le_antisymm (hlimit _ _ fun factor hf => (hbound factor hf).1)
    (hlimit _ _ fun factor hf => (hbound factor hf).2)

end

end JSPPenrose.GeometricMeasure
