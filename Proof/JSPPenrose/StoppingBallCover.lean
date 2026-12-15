module

public import JSPPenrose.StoppingScale
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.Topology.Bases

/-! A countable disjoint family of dyadic stopping balls. -/

@[expose] public section

noncomputable section

namespace JSPPenrose.StoppingScale

open Filter MeasureTheory Metric Set
open scoped Topology

theorem exists_disjoint_stopping_ball_cover
    (function : Point → ℝ) (hcontinuous : Continuous function)
    (region : Set Point) (radius level : ℝ) (hradius : 0 < radius)
    (hlarge : ∀ center ∈ region, ∀ index < 5,
      (⨍ point in ball center (radius * (1 / 2 : ℝ) ^ index), function point) ≤ level) :
    ∃ (indices : Set Point) (scales : Point → ℕ),
      indices ⊆ region ∩ {point | level < function point} ∧
      indices.Countable ∧
      indices.PairwiseDisjoint (fun center => ball center (radius * (1 / 2 : ℝ) ^ scales center)) ∧
      region ∩ {point | level < function point} ⊆
        ⋃ center ∈ indices, ball center (5 * (radius * (1 / 2 : ℝ) ^ scales center)) ∧
      ∀ center ∈ indices,
        5 ≤ scales center ∧
        level < (⨍ point in ball center (radius * (1 / 2 : ℝ) ^ scales center), function point) ∧
        (∀ previous < scales center,
          (⨍ point in ball center (radius * (1 / 2 : ℝ) ^ previous), function point) ≤ level) ∧
        20 * (radius * (1 / 2 : ℝ) ^ scales center) ≤
          radius * (1 / 2 : ℝ) ^ (scales center - 5) := by
  classical
  let active := region ∩ {point | level < function point}
  have hexists : ∀ center : active, ∃ index : ℕ,
      5 ≤ index ∧
      level < (⨍ point in ball (center : Point) (radius * (1 / 2 : ℝ) ^ index), function point) ∧
      (∀ previous < index,
        (⨍ point in ball (center : Point) (radius * (1 / 2 : ℝ) ^ previous), function point) ≤ level) ∧
      20 * (radius * (1 / 2 : ℝ) ^ index) ≤ radius * (1 / 2 : ℝ) ^ (index - 5) := by
    intro center
    exact exists_dyadic_stopping_ball function hcontinuous center radius level hradius
      center.property.2 (hlarge center center.property.1)
  choose selected hselected using hexists
  let scales : Point → ℕ := fun center => if hcenter : center ∈ active then selected ⟨center, hcenter⟩ else 0
  let sizes : Point → ℝ := fun center => radius * (1 / 2 : ℝ) ^ scales center
  have hsizes (center : Point) : 0 < sizes center :=
    mul_pos hradius (pow_pos (by norm_num) _)
  have hbounded : ∀ center ∈ active, sizes center ≤ radius := by
    intro center _
    exact (mul_le_mul_of_nonneg_left
      (pow_le_one₀ (n := scales center) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
        hradius.le).trans_eq (mul_one radius)
  obtain ⟨indices, hsubset, hdisjoint, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball active id sizes radius hbounded 5 (by norm_num)
  have hcountable : indices.Countable :=
    hdisjoint.countable_of_nonempty_interior fun center _ => by
      rw [isOpen_ball.interior_eq]
      exact ⟨center, mem_ball_self (hsizes center)⟩
  refine ⟨indices, scales, hsubset, hcountable, hdisjoint, ?_, ?_⟩
  · intro point hpoint
    obtain ⟨center, hcenter, hball⟩ := hcover point hpoint
    exact mem_iUnion.mpr ⟨center, mem_iUnion.mpr ⟨hcenter, hball (mem_ball_self (hsizes point))⟩⟩
  · intro center hcenter
    have hactive : center ∈ active := hsubset hcenter
    simpa only [scales, dif_pos hactive] using hselected ⟨center, hactive⟩

end JSPPenrose.StoppingScale
