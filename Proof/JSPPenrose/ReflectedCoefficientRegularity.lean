module

public import JSPPenrose.NeumannReflection

/-!
Lipschitz regularity of the reflected principal coefficient. Mixed
normal-tangential entries vanish on the interface, so their odd extensions
have the same Lipschitz constant as the original upper-half-space entries.
-/

@[expose] public section

open scoped NNReal

namespace JSPPenrose.NeumannReflection

noncomputable section

variable {dimension : ℕ}

theorem reflectedMatrix_entry_lipschitz
    (normal : Fin dimension)
    (matrix : CoordinateSpace dimension → Fin dimension → Fin dimension → ℝ)
    (constant : ℝ) (hconstant : 0 ≤ constant)
    (hlipschitz : ∀ row column, ∀ first, 0 ≤ first normal →
      ∀ second, 0 ≤ second normal →
      |matrix first row column - matrix second row column| ≤ constant * ‖first - second‖)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point, point normal = 0 → matrix point row column = 0)
    (row column : Fin dimension) (first second : CoordinateSpace dimension) :
    |reflectedMatrix normal matrix first row column -
      reflectedMatrix normal matrix second row column| ≤ constant * ‖first - second‖ := by
  by_cases hparity : row = normal ↔ column = normal
  · have hsign : reflectionSign normal row * reflectionSign normal column = 1 := by
      by_cases hrow : row = normal
      · have hcolumn := hparity.mp hrow
        simp [reflectionSign, hrow, hcolumn]
      · have hcolumn : column ≠ normal := fun hcolumn => hrow (hparity.mpr hcolumn)
        simp [reflectionSign, hrow, hcolumn]
    simpa only [reflectedMatrix, hsign, evenExtension] using
      evenExtension_lipschitz normal (fun point => matrix point row column) constant hconstant
        (hlipschitz row column) first second
  · have hsign : reflectionSign normal row * reflectionSign normal column = -1 := by
      by_cases hrow : row = normal
      · have hcolumn : column ≠ normal := fun hcolumn =>
          hparity ⟨fun _ => hcolumn, fun _ => hrow⟩
        simp [reflectionSign, hrow, hcolumn]
      · have hcolumn : column = normal := by
          by_contra hcolumn
          exact hparity ⟨fun h => False.elim (hrow h), fun h => False.elim (hcolumn h)⟩
        simp [reflectionSign, hrow, hcolumn]
    simpa only [reflectedMatrix, hsign] using
      oddExtension_lipschitz normal (fun point => matrix point row column) constant hconstant
        (hlipschitz row column) (hmixed row column hparity) first second

theorem reflectedMatrix_entry_lipschitzWith
    (normal : Fin dimension)
    (matrix : CoordinateSpace dimension → Fin dimension → Fin dimension → ℝ)
    (constant : ℝ) (hconstant : 0 ≤ constant)
    (hlipschitz : ∀ row column, ∀ first, 0 ≤ first normal →
      ∀ second, 0 ≤ second normal →
      |matrix first row column - matrix second row column| ≤ constant * ‖first - second‖)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point, point normal = 0 → matrix point row column = 0)
    (row column : Fin dimension) :
    LipschitzWith (Real.toNNReal constant)
      (fun point => reflectedMatrix normal matrix point row column) := by
  apply LipschitzWith.of_dist_le_mul
  intro first second
  simpa only [Real.dist_eq, Real.coe_toNNReal constant hconstant, dist_eq_norm,
    Real.norm_eq_abs] using
    reflectedMatrix_entry_lipschitz normal matrix constant hconstant hlipschitz hmixed
      row column first second

end

end JSPPenrose.NeumannReflection
