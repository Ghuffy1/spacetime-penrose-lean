module

public import JSPPenrose.DeGiorgiPhaseEnergy

/-!
A fixed number of disjoint transition bands forces an upper phase to
have small measure. The number depends on the uniform graph bound and
the low-phase and requested high-phase measures.
-/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev JSPPenrose.NonlinearEvans

theorem exists_finite_band_count
    {dimension : ℕ} (hdimension : 0 < dimension)
    (center : EuclideanSpace ℝ (Fin dimension))
    {innerRadius outerRadius bound lowMass targetMass : ℝ}
    (hinner : 0 < innerRadius) (hgap : innerRadius < outerRadius)
    (hlowMass : 0 < lowMass) (htargetMass : 0 < targetMass) :
    ∃ number : ℕ, 0 < number ∧
      ∀ (function : EuclideanSpace ℝ (Fin dimension) → ℝ), Measurable function →
        ∀ levels : ℕ → ℝ, StrictMono levels →
          ∀ clamped : Fin number → W12 (ball center outerRadius),
            (∀ index, ‖clamped index‖ ≤ bound) →
            (∀ index, ((clamped index : W12 (ball center outerRadius)) : H1amb (ball center outerRadius)) 0
              =ᵐ[volume.restrict (ball center outerRadius)] fun point =>
                intervalClamp (levels index.val) (levels (index.val + 1)) (function point)) →
            lowMass ≤ (volume.restrict (ball center innerRadius)).real
              {point | function point ≤ levels 0} →
            (volume.restrict (ball center innerRadius)).real
              {point | levels number ≤ function point} < targetMass := by
  classical
  let measure := volume.restrict (ball center innerRadius)
  let phaseMass := min lowMass targetMass
  have hphaseMass : 0 < phaseMass := lt_min hlowMass htargetMass
  obtain ⟨transitionMass, htransitionMass, htransition⟩ :=
    transition_bound_for_clamped_graph (bound := bound) hdimension center hinner hgap hphaseMass
  obtain ⟨number, hnumber⟩ := exists_nat_gt (measure.real univ / transitionMass)
  have hnumberPositive : 0 < number := by
    have hquotient : 0 ≤ measure.real univ / transitionMass :=
      div_nonneg ENNReal.toReal_nonneg htransitionMass.le
    have : (0 : ℝ) < number := lt_of_le_of_lt hquotient hnumber
    exact_mod_cast this
  have hmassExceeded : measure.real univ < (number : ℝ) * transitionMass :=
    (div_lt_iff₀ htransitionMass).mp hnumber
  refine ⟨number, hnumberPositive, ?_⟩
  intro function hmeasurable levels hlevels clamped hnorm hclamped hlow
  by_contra hnotSmall
  have hhigh : targetMass ≤ measure.real {point | levels number ≤ function point} :=
    le_of_not_gt hnotSmall
  let band := fun index : Fin number =>
    {point | levels index.val < function point ∧ function point < levels (index.val + 1)}
  have hband (index : Fin number) : transitionMass ≤ measure.real (band index) := by
    apply htransition function hmeasurable (levels index.val) (levels (index.val + 1))
      (hlevels (Nat.lt_succ_self _)) (clamped index) (hnorm index) (hclamped index)
    · have hlowIncluded : {point | function point ≤ levels 0} ⊆
          {point | function point ≤ levels index.val} := by
        intro point hpoint
        exact hpoint.trans (hlevels.monotone (Nat.zero_le _))
      exact (min_le_left lowMass targetMass).trans
        (hlow.trans (measureReal_mono hlowIncluded))
    · have hhighIncluded : {point | levels number ≤ function point} ⊆
          {point | levels (index.val + 1) ≤ function point} := by
        intro point hpoint
        exact (hlevels.monotone (Nat.succ_le_of_lt index.isLt)).trans hpoint
      exact (min_le_right lowMass targetMass).trans
        (hhigh.trans (measureReal_mono hhighIncluded))
  have hbandMeasurable (index : Fin number) : MeasurableSet (band index) :=
    (measurableSet_lt measurable_const hmeasurable).inter
      (measurableSet_lt hmeasurable measurable_const)
  have hdisjoint : Pairwise (fun first second => Disjoint (band first) (band second)) := by
    intro first second hne
    apply Set.disjoint_left.mpr
    intro point hfirst hsecond
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with horder | horder
    · have hbetween := hlevels.monotone (Nat.succ_le_of_lt horder)
      exact (not_lt_of_ge (hbetween.trans hsecond.1.le)) hfirst.2
    · have hbetween := hlevels.monotone (Nat.succ_le_of_lt horder)
      exact (not_lt_of_ge (hbetween.trans hfirst.1.le)) hsecond.2
  have hsumLower : (number : ℝ) * transitionMass ≤ ∑ index : Fin number, measure.real (band index) := by
    calc
      _ = ∑ _index : Fin number, transitionMass := by simp
      _ ≤ _ := Finset.sum_le_sum fun index _ => hband index
  have hsumUpper : (∑ index : Fin number, measure.real (band index)) ≤ measure.real univ :=
    sum_measureReal_le_measureReal_univ (μ := measure)
      (fun index _ => hbandMeasurable index) (fun first _ second _ hne => hdisjoint hne)
  linarith

end

end JSPPenrose.DeGiorgi
