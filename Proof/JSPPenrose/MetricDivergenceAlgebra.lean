module

public import JSPPenrose.CoordinateLaplacian

/-!
The three-dimensional contraction identity underlying the divergence
formula for the inverse metric density.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open scoped BigOperators

theorem inverseMetric_divergence_algebra (inverse : CovariantTensor)
    (derivative : SpatialIndex → CovariantTensor)
    (hinverse : ∀ i j, inverse i j = inverse j i)
    (hderivative : ∀ i a b, derivative i a b = derivative i b a) (index : SpatialIndex) :
    (∑ i, (((∑ a, ∑ b, inverse b a * derivative i a b) / 2) * inverse i index -
        (∑ a, ∑ b, inverse i a * derivative i a b * inverse b index))) =
      -(∑ a, ∑ b, inverse a b *
        ((∑ l, inverse index l * (derivative a l b + derivative b a l - derivative l a b)) / 2)) := by
  have h10 := hinverse 1 0
  have h20 := hinverse 2 0
  have h21 := hinverse 2 1
  have hd10 (i : SpatialIndex) := hderivative i 1 0
  have hd20 (i : SpatialIndex) := hderivative i 2 0
  have hd21 (i : SpatialIndex) := hderivative i 2 1
  fin_cases index
  all_goals
    simp only [Fin.sum_univ_succ]
    norm_num
    simp only [h10, h20, h21, hd10, hd20, hd21]
    ring

end

end JSPPenrose
