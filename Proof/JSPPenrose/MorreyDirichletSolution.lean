module

public import JSPPenrose.WeightedH01Source

/-! A Dirichlet correction for the actual Morrey source measure and measurable elliptic field. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set EllipticPdes
open scoped ENNReal RealInnerProductSpace

theorem exists_morrey_dirichlet_solution
    (center : EuclideanSpace ℝ (Fin 3)) (radius commonRadius massBound beta epsilon : ℝ)
    (hradius : 0 < radius) (hsmall : 2 * radius ≤ commonRadius) (hmassBound : 0 ≤ massBound)
    (hepsilon : 0 < epsilon) (hepsilonSmall : epsilon < 1) (hgap : epsilon < beta)
    (measure : Measure (EuclideanSpace ℝ (Fin 3))) [SFinite measure]
    (habsolutelyContinuous : measure ≪ volume)
    (hmorrey : ∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
      measure (closedBall point size) ≤ ENNReal.ofReal (massBound * size ^ (1 + beta)))
    (coefficient : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hmeasurable : AEStronglyMeasurable coefficient (volume.restrict (ball center radius)))
    (coefficientBound : ℝ)
    (hcoefficientBound : ∀ᵐ point ∂volume.restrict (ball center radius),
      ‖coefficient point‖ ≤ coefficientBound)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hcoercive : ∀ᵐ point ∂volume.restrict (ball center radius),
      ∀ vector : EuclideanSpace ℝ (Fin 3), ellipticity * ‖vector‖ ^ (2 : ℕ) ≤
        inner ℝ (coefficient point vector) vector) :
    ∃ function : H1Graph.H01 volume (ball center radius), ∀ test : H1Graph.H01 volume (ball center radius),
      (∫ point in ball center radius,
        inner ℝ (coefficient point (H1Graph.gradL function.val point))
          (H1Graph.gradL test.val point)) =
        ∫ point in ball center radius, H1Graph.fnL test.val point ∂measure := by
  obtain ⟨gradientConstant, hgradientConstant, valueConstant, hvalueConstant, htrace⟩ :=
    exists_h01_morrey_trace_constants center radius commonRadius massBound beta epsilon
      hradius hsmall hmassBound hepsilon hepsilonSmall hgap
  have hmass : measure (ball center radius) ≤ ENNReal.ofReal (massBound * radius ^ (1 + beta)) :=
    (measure_mono ball_subset_closedBall).trans
      (hmorrey center (mem_ball_self hradius) radius hradius (by linarith))
  letI : IsFiniteMeasure (measure.restrict (ball center radius)) :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmass)
  have hactualTrace (function : H1Graph.H01 volume (ball center radius)) :
      (∫⁻ point in ball center radius,
        ENNReal.ofReal (H1Graph.fnL function.val point ^ (2 : ℕ)) ∂measure) ≤
      ENNReal.ofReal ((gradientConstant + valueConstant) * ‖function.val‖ ^ (2 : ℕ)) := by
    apply (htrace measure habsolutelyContinuous hmorrey function).trans
    apply ENNReal.ofReal_le_ofReal
    have hgradientSq : ‖H1Graph.gradL function.val‖ ^ (2 : ℕ) ≤ ‖function.val‖ ^ (2 : ℕ) :=
      pow_le_pow_left₀ (norm_nonneg _) (H1Graph.norm_gradL_le function.val) 2
    have hvalueSq : ‖H1Graph.fnL function.val‖ ^ (2 : ℕ) ≤ ‖function.val‖ ^ (2 : ℕ) :=
      pow_le_pow_left₀ (norm_nonneg _) (H1Graph.norm_fnL_le function.val) 2
    have hsum := add_le_add (mul_le_mul_of_nonneg_left hgradientSq hgradientConstant)
      (mul_le_mul_of_nonneg_left hvalueSq hvalueConstant)
    simpa only [add_mul] using hsum
  exact WeightedH01Source.exists_weighted_dirichlet_solution center radius coefficient hmeasurable
    coefficientBound hcoefficientBound ellipticity hellipticity hcoercive
    (measure.restrict (ball center radius)) (habsolutelyContinuous.restrict _)
    (gradientConstant + valueConstant) (add_nonneg hgradientConstant hvalueConstant) hactualTrace

end

end JSPPenrose
