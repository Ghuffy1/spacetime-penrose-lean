module

public import JSPPenrose.AffineOscillationContraction
public import JSPPenrose.LocalEllipticRestriction
public import JSPPenrose.NestedOscillationIntervals

/-!
Actual measurable-coefficient solutions have nested value intervals on
quarter-scale balls. Their widths decay with one geometric rate fixed
by the ellipticity bounds.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity
open JSPPenrose.NonlinearEvans

def quarterRadius (radius : ℝ) (index : ℕ) : ℝ := radius * (1 / 4 : ℝ) ^ index

theorem quarterRadius_pos {radius : ℝ} (hradius : 0 < radius) (index : ℕ) :
    0 < quarterRadius radius index := by
  exact mul_pos hradius (pow_pos (by norm_num) _)

theorem quarterRadius_le {radius : ℝ} (hradius : 0 ≤ radius) (index : ℕ) :
    quarterRadius radius index ≤ radius := by
  exact (mul_le_mul_of_nonneg_left
    (pow_le_one₀ (n := index) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)) hradius).trans_eq (mul_one radius)

theorem quarterRadius_succ (radius : ℝ) (index : ℕ) :
    quarterRadius radius (index + 1) = quarterRadius radius index / 4 := by
  simp only [quarterRadius, pow_succ]
  ring

theorem quarterRadius_sqrt {radius : ℝ} (hradius : 0 ≤ radius) (index : ℕ) :
    quarterRadius radius index ^ (1 / 2 : ℝ) =
      radius ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ index := by
  have hquarter : ((1 / 4 : ℝ) ^ index) ^ (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ index := by
    rw [← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hroot : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num]
      simpa only [one_div, Nat.cast_ofNat] using Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (2 : ℕ) ≠ 0)
    rw [hroot]
  rw [quarterRadius, Real.mul_rpow hradius (pow_nonneg (by norm_num) _), hquarter]

theorem exists_geometric_elliptic_oscillation
    (ellipticity coefficientBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound) :
    ∃ rate, 0 < rate ∧ rate < 1 ∧ ∃ boundConstant > 0,
      ∀ (center : EuclideanSpace ℝ (Fin 3)) (radius : ℝ), 0 < radius →
        ∀ graph : H1amb (ball center radius), graph ∈ W12 (ball center radius) →
        ∀ (coefficient : EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (flux forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (ball center radius))),
        (∀ᵐ point ∂volume.restrict (ball center radius), ∀ vector,
          ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector) →
        (∀ᵐ point ∂volume.restrict (ball center radius), ‖coefficient point‖ ≤ coefficientBound) →
        (flux =ᵐ[volume.restrict (ball center radius)] fun point =>
          coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point) →
        (∀ test : H01 (ball center radius),
          inner ℝ flux (vectorOfClasses (fun index => (test : H1amb (ball center radius)) index.succ)) = 0) →
        MemLp forcing 6 (volume.restrict (ball center radius)) →
        ∀ initialLower initialUpper : ℝ, initialLower ≤ initialUpper →
        (∀ᵐ point ∂volume.restrict (ball center radius),
          initialLower ≤ graph 0 point ∧ graph 0 point ≤ initialUpper) →
        ∃ lower upper : ℕ → ℝ,
          lower 0 = initialLower ∧ upper 0 = initialUpper ∧ Monotone lower ∧ Antitone upper ∧
          (∀ index, lower index ≤ upper index) ∧
          (∀ index, ∀ᵐ point ∂volume.restrict (ball center (quarterRadius radius index)),
            lower index ≤ graph 0 point ∧ graph 0 point ≤ upper index) ∧
          ∀ index, upper index - lower index ≤
            boundConstant * (initialUpper - initialLower + radius ^ (1 / 2 : ℝ) *
              (eLpNorm forcing 6 (volume.restrict (ball center radius))).toReal) * rate ^ index := by
  obtain ⟨contraction, hcontraction, hcontractionSmall, sourceConstant, hsourceConstant, hcontract⟩ :=
    exists_affine_oscillation_contraction ellipticity coefficientBound hellipticity hcoefficientBound
  let rate := (1 + max contraction (1 / 2 : ℝ)) / 2
  have hrate : 0 < rate := by dsimp only [rate]; positivity
  have hmaximum : max contraction (1 / 2 : ℝ) < 1 := max_lt hcontractionSmall (by norm_num)
  have hrateSmall : rate < 1 := by dsimp only [rate]; linarith
  have hcontractionRate : contraction < rate := by
    dsimp only [rate]
    linarith [le_max_left contraction (1 / 2 : ℝ)]
  have hhalfRate : (1 / 2 : ℝ) ≤ rate := by
    dsimp only [rate]
    linarith [le_max_right contraction (1 / 2 : ℝ)]
  have hdenominator : 0 < rate - contraction := sub_pos.mpr hcontractionRate
  let boundConstant := 1 + sourceConstant / (rate - contraction)
  have hconstant : 0 < boundConstant := by dsimp only [boundConstant]; positivity
  refine ⟨rate, hrate, hrateSmall, boundConstant, hconstant, ?_⟩
  intro center radius hradius graph hgraph coefficient flux forcing hcoercive hbound hflux hweak
    hforcing initialLower initialUpper hinitialOrder hinitialRange
  let size := radius ^ (1 / 2 : ℝ) * (eLpNorm forcing 6 (volume.restrict (ball center radius))).toReal
  have hsize : 0 ≤ size := mul_nonneg (Real.rpow_nonneg hradius.le _) ENNReal.toReal_nonneg
  have hstep (index : ℕ) (lower upper : ℝ) (horder : lower ≤ upper)
      (hrange : ∀ᵐ point ∂volume.restrict (ball center (quarterRadius radius index)),
        lower ≤ graph 0 point ∧ graph 0 point ≤ upper) :
      ∃ newLower newUpper, lower ≤ newLower ∧ newUpper ≤ upper ∧ newLower ≤ newUpper ∧
        (∀ᵐ point ∂volume.restrict (ball center (quarterRadius radius (index + 1))),
          newLower ≤ graph 0 point ∧ graph 0 point ≤ newUpper) ∧
        newUpper - newLower ≤ contraction * (upper - lower) +
          sourceConstant * size * (1 / 2 : ℝ) ^ index := by
    have hsubset : ball center (quarterRadius radius index) ⊆ ball center radius :=
      ball_subset_ball (quarterRadius_le hradius.le index)
    obtain ⟨restrictedGraph, restrictedFlux, restrictedForcing, hrestrictedGraph, hcomponents,
      hforcingFormula, hrestrictedCoercive, hrestrictedBound, hrestrictedFlux, hrestrictedWeak⟩ :=
      exists_restricted_elliptic_equation isOpen_ball.measurableSet isOpen_ball.measurableSet
        hsubset graph hgraph coefficient flux forcing ellipticity coefficientBound
        hcoercive hbound hflux hweak
    obtain ⟨hrestrictedSix, hrestrictedNorm⟩ :=
      restricted_forcing_six_bound hsubset forcing hforcing restrictedForcing hforcingFormula
    have hrestrictedRange : ∀ᵐ point ∂volume.restrict (ball center (quarterRadius radius index)),
        lower ≤ restrictedGraph 0 point ∧ restrictedGraph 0 point ≤ upper := by
      filter_upwards [hcomponents 0, hrange] with point hequal hpoint
      simpa only [hequal] using hpoint
    obtain ⟨newLower, newUpper, hlower, hupper, hnewOrder, hnewRange, hwidth⟩ :=
      hcontract center (quarterRadius radius index) (quarterRadius_pos hradius index)
        restrictedGraph hrestrictedGraph coefficient restrictedFlux restrictedForcing
        hrestrictedCoercive hrestrictedBound hrestrictedFlux hrestrictedWeak hrestrictedSix
        lower upper horder hrestrictedRange
    refine ⟨newLower, newUpper, hlower, hupper, hnewOrder, ?_, ?_⟩
    · rw [quarterRadius_succ]
      have hcomponentInner := ae_restrict_of_ae_restrict_of_subset
        (ball_subset_ball (by linarith [quarterRadius_pos hradius index] :
          quarterRadius radius index / 4 ≤ quarterRadius radius index)) (hcomponents 0)
      filter_upwards [hcomponentInner, hnewRange] with point hequal hpoint
      simpa only [hequal] using hpoint
    · calc
        newUpper - newLower ≤ contraction * (upper - lower) + sourceConstant *
            quarterRadius radius index ^ (1 / 2 : ℝ) *
              (eLpNorm restrictedForcing 6
                (volume.restrict (ball center (quarterRadius radius index)))).toReal := hwidth
        _ ≤ contraction * (upper - lower) + sourceConstant *
            quarterRadius radius index ^ (1 / 2 : ℝ) *
              (eLpNorm forcing 6 (volume.restrict (ball center radius))).toReal :=
          add_le_add_right (mul_le_mul_of_nonneg_left hrestrictedNorm
            (mul_nonneg hsourceConstant.le
              (Real.rpow_nonneg (quarterRadius_pos hradius index).le (1 / 2 : ℝ)))) _
        _ = _ := by rw [quarterRadius_sqrt hradius.le]; dsimp only [size]; ring
  obtain ⟨lower, upper, hlowerZero, hupperZero, hlowerMono, hupperAnti, horder, hrange, hwidthStep⟩ :=
    exists_nested_oscillation_intervals volume (fun index => ball center (quarterRadius radius index))
      (graph 0) contraction (fun index => sourceConstant * size * (1 / 2 : ℝ) ^ index)
      initialLower initialUpper hinitialOrder (by simpa only [quarterRadius, pow_zero, mul_one] using hinitialRange) hstep
  let widthBound := initialUpper - initialLower + sourceConstant * size / (rate - contraction)
  have hwidthBound : ∀ index, upper index - lower index ≤ widthBound * rate ^ index := by
    apply geometric_oscillation_bound hcontraction.le (by norm_num : (0 : ℝ) ≤ 1 / 2) hhalfRate
      hrate.le (mul_nonneg hsourceConstant.le hsize)
    · rw [hlowerZero, hupperZero]
      dsimp only [widthBound]
      exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hsourceConstant.le hsize)
        (sub_pos.mpr hcontractionRate).le)
    · dsimp only [widthBound]
      rw [add_mul, div_mul_cancel₀ _ (sub_pos.mpr hcontractionRate).ne']
      exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hinitialOrder)
        (sub_pos.mpr hcontractionRate).le)
    · exact hwidthStep
  refine ⟨lower, upper, hlowerZero, hupperZero, hlowerMono, hupperAnti, horder, hrange, ?_⟩
  intro index
  apply (hwidthBound index).trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hrate.le index)
  have hboundOne : 1 ≤ boundConstant := by
    dsimp only [boundConstant]
    exact le_add_of_nonneg_right (div_nonneg hsourceConstant.le (sub_pos.mpr hcontractionRate).le)
  have hboundSource : sourceConstant / (rate - contraction) ≤ boundConstant := by
    dsimp only [boundConstant]
    exact le_add_of_nonneg_left zero_le_one
  change initialUpper - initialLower + sourceConstant * size / (rate - contraction) ≤
    boundConstant * (initialUpper - initialLower + size)
  rw [show sourceConstant * size / (rate - contraction) =
      (sourceConstant / (rate - contraction)) * size by ring, mul_add]
  exact add_le_add
    (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hboundOne (sub_nonneg.mpr hinitialOrder))
    (mul_le_mul_of_nonneg_right hboundSource hsize)

end

end JSPPenrose.DeGiorgi
