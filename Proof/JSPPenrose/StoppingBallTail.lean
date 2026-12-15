module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Tail estimates from a disjoint family of stopping regions. -/

@[expose] public section

noncomputable section

namespace JSPPenrose.StoppingBallTail

open Filter MeasureTheory Set
open scoped ENNReal BigOperators Function

theorem mass_le_twice_superlevel_mass
    {X : Type*} [MeasurableSpace X] (measure : Measure X)
    (function : X → ℝ) (hmeasurable : Measurable function)
    (region : Set X) (hregion : MeasurableSet region)
    (level : ℝ) (hlevel : 0 ≤ level)
    (hmassFinite : (∫⁻ point in region, ENNReal.ofReal (function point) ∂measure) ≠ ∞)
    (hmass : ENNReal.ofReal level * measure region ≤
      ∫⁻ point in region, ENNReal.ofReal (function point) ∂measure) :
    (∫⁻ point in region, ENNReal.ofReal (function point) ∂measure) ≤
      2 * ∫⁻ point in region ∩ {point | level / 2 < function point},
        ENNReal.ofReal (function point) ∂measure := by
  let upper := region ∩ {point | level / 2 < function point}
  let lower := region ∩ {point | function point ≤ level / 2}
  have hupper : MeasurableSet upper := hregion.inter (measurableSet_lt measurable_const hmeasurable)
  have hlower : MeasurableSet lower := hregion.inter (measurableSet_le hmeasurable measurable_const)
  have hunion : upper ∪ lower = region := by
    ext point
    simp only [upper, lower, mem_union, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hpoint
      exact (lt_or_ge (level / 2) (function point)).elim
        (fun h => Or.inl ⟨hpoint, h⟩) (fun h => Or.inr ⟨hpoint, h⟩)
  have hdisjoint : Disjoint upper lower := by
    apply Set.disjoint_left.mpr
    intro point hfirst hsecond
    exact (not_lt_of_ge (show function point ≤ level / 2 from hsecond.2)) (show level / 2 < function point from hfirst.2)
  let totalMass := ∫⁻ point in region, ENNReal.ofReal (function point) ∂measure
  let upperMass := ∫⁻ point in upper, ENNReal.ofReal (function point) ∂measure
  let lowerMass := ∫⁻ point in lower, ENNReal.ofReal (function point) ∂measure
  have hsplit : totalMass = upperMass + lowerMass := by
    dsimp only [totalMass, upperMass, lowerMass]
    rw [← lintegral_union hlower hdisjoint, hunion]
  have hlowerBound : lowerMass ≤ ENNReal.ofReal (level / 2) * measure region := by
    calc
      _ ≤ ∫⁻ point in lower, ENNReal.ofReal (level / 2) ∂measure := by
        apply setLIntegral_mono' hlower
        intro point hpoint
        exact ENNReal.ofReal_le_ofReal hpoint.2
      _ = ENNReal.ofReal (level / 2) * measure lower := setLIntegral_const _ _
      _ ≤ _ := mul_le_mul_right (measure_mono inter_subset_left) _
  have hhalfLevel : (2 : ℝ≥0∞) * ENNReal.ofReal (level / 2) = ENNReal.ofReal level := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have htwiceLower : 2 * lowerMass ≤ totalMass := by
    calc
      _ ≤ 2 * (ENNReal.ofReal (level / 2) * measure region) := mul_le_mul_right hlowerBound _
      _ = ENNReal.ofReal level * measure region := by rw [← mul_assoc, hhalfLevel]
      _ ≤ _ := hmass
  have hupperFinite : upperMass ≠ ∞ := ne_top_of_le_ne_top hmassFinite
    (lintegral_mono_set inter_subset_left)
  have hlowerFinite : lowerMass ≠ ∞ := ne_top_of_le_ne_top hmassFinite
    (lintegral_mono_set inter_subset_left)
  have hsplitReal : totalMass.toReal = upperMass.toReal + lowerMass.toReal := by
    rw [hsplit, ENNReal.toReal_add hupperFinite hlowerFinite]
  have htwiceLowerReal := ENNReal.toReal_mono hmassFinite htwiceLower
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at htwiceLowerReal
  have hbound : totalMass.toReal ≤ 2 * upperMass.toReal := by linarith
  apply (ENNReal.toReal_le_toReal hmassFinite
    (ENNReal.mul_ne_top (by norm_num) hupperFinite)).mp
  simpa only [upperMass, upper, ENNReal.toReal_mul, ENNReal.toReal_ofNat] using hbound

theorem tail_bound_of_disjoint_cover
    {X Index : Type*} [MeasurableSpace X] [Countable Index]
    (measure : Measure X) (weight : X → ℝ≥0∞)
    (inner outer : Set X) (houter : MeasurableSet outer)
    (small large : Index → Set X)
    (hsmall : ∀ index, MeasurableSet (small index))
    (hdisjoint : Pairwise (Disjoint on small))
    (hcontain : ∀ index, small index ⊆ outer)
    (hcover : inner ⊆ ⋃ index, large index)
    (function : X → ℝ) (hmeasurable : Measurable function) (coefficient level power : ℝ)
    (hlocal : ∀ index,
      (∫⁻ point in large index, weight point ∂measure) ≤
        ENNReal.ofReal coefficient * ENNReal.ofReal (level ^ (power - 1)) *
          (∫⁻ point in small index ∩ {point | level / 2 < function point},
            ENNReal.ofReal (function point) ∂measure)) :
    (∫⁻ point in inner, weight point ∂measure) ≤
      ENNReal.ofReal coefficient * ENNReal.ofReal (level ^ (power - 1)) *
        (∫⁻ point in outer ∩ {point | level / 2 < function point},
          ENNReal.ofReal (function point) ∂measure) := by
  let pieces := fun index => small index ∩ {point | level / 2 < function point}
  have hpieceDisjoint : Pairwise (Disjoint on pieces) := by
    intro first second hne
    exact (hdisjoint hne).mono inter_subset_left inter_subset_left
  have hpiecesSubset : (⋃ index, pieces index) ⊆ outer ∩ {point | level / 2 < function point} := by
    intro point hpoint
    obtain ⟨index, hindex⟩ := mem_iUnion.mp hpoint
    exact ⟨hcontain index hindex.1, hindex.2⟩
  calc
    _ ≤ ∫⁻ point in ⋃ index, large index, weight point ∂measure := lintegral_mono_set hcover
    _ ≤ ∑' index, ∫⁻ point in large index, weight point ∂measure := lintegral_iUnion_le _ _
    _ ≤ ∑' index, ENNReal.ofReal coefficient * ENNReal.ofReal (level ^ (power - 1)) *
        (∫⁻ point in pieces index, ENNReal.ofReal (function point) ∂measure) :=
      ENNReal.tsum_le_tsum hlocal
    _ = ENNReal.ofReal coefficient * ENNReal.ofReal (level ^ (power - 1)) *
        (∫⁻ point in ⋃ index, pieces index, ENNReal.ofReal (function point) ∂measure) := by
      have hintegral := lintegral_iUnion (μ := measure)
        (fun index => (hsmall index).inter (measurableSet_lt measurable_const hmeasurable))
        hpieceDisjoint (fun point => ENNReal.ofReal (function point))
      rw [hintegral, ENNReal.tsum_mul_left]
    _ ≤ _ := mul_le_mul_right (lintegral_mono_set hpiecesSubset) _

end JSPPenrose.StoppingBallTail
