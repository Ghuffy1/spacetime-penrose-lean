module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.Linarith

/-!
Infimum comparisons used by the geometric enclosure construction.
The admissible sets are explicit parameters here. Their geometric realization
as all smooth enclosing cuts is a separate obligation in the full theorem.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

def enclosingAreas {Cut : Type*} (admissible : Set Cut) (area : Cut → ℝ) : Set ℝ :=
  area '' admissible

def minimumEnclosingArea {Cut : Type*} (admissible : Set Cut) (area : Cut → ℝ) : ℝ :=
  sInf (enclosingAreas admissible area)

theorem enclosingAreas_bddBelow {Cut : Type*} {admissible : Set Cut} {area : Cut → ℝ}
    (harea : ∀ cut ∈ admissible, 0 ≤ area cut) : BddBelow (enclosingAreas admissible area) := by
  refine ⟨0, ?_⟩
  rintro value ⟨cut, hcut, rfl⟩
  exact harea cut hcut

theorem minimumEnclosingArea_nonneg {Cut : Type*} {admissible : Set Cut} {area : Cut → ℝ}
    (hne : admissible.Nonempty) (harea : ∀ cut ∈ admissible, 0 ≤ area cut) :
    0 ≤ minimumEnclosingArea admissible area := by
  apply le_csInf (hne.image area)
  rintro value ⟨cut, hcut, rfl⟩
  exact harea cut hcut

theorem minimumEnclosingArea_le_cut {Cut : Type*} {admissible : Set Cut} {area : Cut → ℝ}
    (harea : ∀ cut ∈ admissible, 0 ≤ area cut) {cut : Cut} (hcut : cut ∈ admissible) :
    minimumEnclosingArea admissible area ≤ area cut := by
  apply csInf_le (enclosingAreas_bddBelow harea)
  exact ⟨cut, hcut, rfl⟩

theorem minimumEnclosingArea_comparison {OriginalCut ModifiedCut : Type*}
    {original : Set OriginalCut} {modified : Set ModifiedCut}
    {originalArea : OriginalCut → ℝ} {modifiedArea : ModifiedCut → ℝ}
    {factor : ℝ} (hfactor : 0 < factor)
    (horiginalArea : ∀ cut ∈ original, 0 ≤ originalArea cut)
    (hmodified : modified.Nonempty)
    (hcomparison : ∀ cut ∈ modified,
      ∃ originalCut ∈ original, originalArea originalCut ≤ factor * modifiedArea cut) :
    minimumEnclosingArea original originalArea ≤
      factor * minimumEnclosingArea modified modifiedArea := by
  have hbound : minimumEnclosingArea original originalArea / factor ≤
      minimumEnclosingArea modified modifiedArea := by
    apply le_csInf (hmodified.image modifiedArea)
    rintro value ⟨cut, hcut, rfl⟩
    obtain ⟨originalCut, horiginalCut, harea⟩ := hcomparison cut hcut
    apply (div_le_iff₀ hfactor).mpr
    calc
      minimumEnclosingArea original originalArea ≤ originalArea originalCut :=
        minimumEnclosingArea_le_cut horiginalArea horiginalCut
      _ ≤ factor * modifiedArea cut := harea
      _ = modifiedArea cut * factor := mul_comm _ _
  have := (div_le_iff₀ hfactor).mp hbound
  simpa only [mul_comm] using this

end

end JSPPenrose
