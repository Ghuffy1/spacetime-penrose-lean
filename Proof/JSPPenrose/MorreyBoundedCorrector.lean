module

public import JSPPenrose.MorreyUniformSobolev
public import JSPPenrose.MorreyDirichletLInfinity
public import JSPPenrose.MorreySmallFormBound

/-! A common small bounded Dirichlet corrector for the actual Morrey source and measurable operator. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set EllipticPdes
open scoped Topology ENNReal RealInnerProductSpace

theorem exists_common_bounded_morrey_corrector
    (commonRadius massCoefficient beta ellipticity : ℝ)
    (hcommonRadius : 0 < commonRadius) (hmassCoefficient : 0 ≤ massCoefficient)
    (hbeta : 0 < beta) (hellipticity : 0 < ellipticity) :
    ∃ constant > 0,
      ∀ (center : EuclideanSpace ℝ (Fin 3)) (radius : ℝ),
        0 < radius → radius ≤ 1 → 2 * radius ≤ commonRadius →
        ∀ (measure : Measure (EuclideanSpace ℝ (Fin 3))) [SFinite measure],
          measure ≪ volume →
          (∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
            measure (closedBall point size) ≤ ENNReal.ofReal (massCoefficient * size ^ (1 + beta))) →
          ∀ (coefficient : EuclideanSpace ℝ (Fin 3) →
            EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
            AEStronglyMeasurable coefficient (volume.restrict (ball center radius)) →
            ∀ coefficientBound : ℝ,
              (∀ᵐ point ∂volume.restrict (ball center radius), ‖coefficient point‖ ≤ coefficientBound) →
              (∀ᵐ point ∂volume.restrict (ball center radius),
                ∀ vector : EuclideanSpace ℝ (Fin 3), ellipticity * ‖vector‖ ^ (2 : ℕ) ≤
                  inner ℝ (coefficient point vector) vector) →
              ∃ function : H1Graph.H01 volume (ball center radius),
                (∀ test : H1Graph.H01 volume (ball center radius),
                  (∫ point in ball center radius,
                    inner ℝ (coefficient point (H1Graph.gradL function.val point))
                      (H1Graph.gradL test.val point)) =
                    ∫ point in ball center radius, H1Graph.fnL test.val point ∂measure) ∧
                (∀ᵐ point ∂volume.restrict (ball center radius),
                  0 ≤ H1Graph.fnL function.val point ∧
                    H1Graph.fnL function.val point ≤ constant * radius ^ beta) := by
  let epsilon := min (beta / 2) (1 / 2)
  have hepsilon : 0 < epsilon := lt_min (by linarith) (by norm_num)
  have hepsilonSmall : epsilon < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hgap : epsilon < beta := (min_le_left _ _).trans_lt (by linarith)
  let power := 2 + beta / (1 + epsilon)
  have hdenominator : 0 < 1 + epsilon := by linarith
  have hquotient : 0 < beta / (1 + epsilon) := div_pos hbeta hdenominator
  have hpower : 2 < power := by dsimp only [power]; linarith
  have hpowerGap : power < 2 + 2 * beta / (1 + epsilon) := by
    dsimp only [power]
    rw [mul_div_assoc]
    linarith only [hquotient]
  obtain ⟨sobolevConstant, hsobolevConstant, hsobolev⟩ :=
    exists_scaled_morrey_gradient_sobolev_bound beta epsilon power hepsilon hepsilonSmall hgap
      (by linarith) hpowerGap
  let massBound := max 1 massCoefficient
  have hmassBound : 0 < massBound := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let heightFactor := 2 * (2 : ℝ) ^ (1 / (power - 2)) / ellipticity
  let constant := heightFactor * sobolevConstant ^ (2 / power) * massBound
  have hconstant : 0 < constant := by dsimp only [constant, heightFactor]; positivity
  refine ⟨constant, hconstant, ?_⟩
  intro center radius hradius hunit hsmall measure hfinite habsolutelyContinuous hmorrey
    coefficient hmeasurable coefficientBound hcoefficientBound hcoercive
  have hmorreyLarger : ∀ point ∈ ball center radius, ∀ size : ℝ,
      0 < size → size ≤ commonRadius →
      measure (closedBall point size) ≤ ENNReal.ofReal (massBound * size ^ (1 + beta)) := by
    intro point hpoint size hsize hsizeBound
    exact (hmorrey point hpoint size hsize hsizeBound).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hsize.le _)))
  obtain ⟨function, hequation⟩ := exists_morrey_dirichlet_solution center radius commonRadius
    massCoefficient beta epsilon hradius hsmall hmassCoefficient hepsilon hepsilonSmall hgap
    measure habsolutelyContinuous hmorrey coefficient hmeasurable coefficientBound hcoefficientBound
    ellipticity hellipticity hcoercive
  have hmass : measure (ball center radius) ≤ ENNReal.ofReal (massBound * radius ^ (1 + beta)) :=
    (measure_mono ball_subset_closedBall).trans
      (hmorreyLarger center (mem_ball_self hradius) radius hradius (by linarith))
  let sourceMeasure := measure.restrict (ball center radius)
  letI : IsFiniteMeasure sourceMeasure :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmass)
  have hsourceAC : sourceMeasure ≪ volume.restrict (ball center radius) :=
    habsolutelyContinuous.restrict _
  let localSobolevConstant := sobolevConstant * massBound * radius ^ (1 + beta - power / 2)
  have hlocalSobolevConstant : 0 < localSobolevConstant := by
    dsimp only [localSobolevConstant]
    positivity
  have hlocalSobolev (test : H1Graph.H01 volume (ball center radius)) :
      (∫⁻ point, ENNReal.ofReal (‖H1Graph.fnL test.val point‖ ^ power) ∂sourceMeasure) ≤
        ENNReal.ofReal (localSobolevConstant * ‖H1Graph.gradL test.val‖ ^ power) :=
    hsobolev center radius commonRadius massBound hradius hunit hsmall hmassBound measure
      habsolutelyContinuous hmorreyLarger test
  obtain ⟨gradientConstant, hgradientConstant, valueConstant, hvalueConstant, htrace⟩ :=
    exists_h01_morrey_trace_constants center radius commonRadius massCoefficient beta epsilon
      hradius hsmall hmassCoefficient hepsilon hepsilonSmall hgap
  have hactualTrace (test : H1Graph.H01 volume (ball center radius)) :
      (∫⁻ point, ENNReal.ofReal (H1Graph.fnL test.val point ^ (2 : ℕ)) ∂sourceMeasure) ≤
        ENNReal.ofReal ((gradientConstant + valueConstant) * ‖test.val‖ ^ (2 : ℕ)) := by
    apply (htrace measure habsolutelyContinuous hmorrey test).trans
    apply ENNReal.ofReal_le_ofReal
    have hgradientSq := pow_le_pow_left₀ (norm_nonneg (H1Graph.gradL test.val))
      (H1Graph.norm_gradL_le test.val) 2
    have hvalueSq := pow_le_pow_left₀ (norm_nonneg (H1Graph.fnL test.val))
      (H1Graph.norm_fnL_le test.val) 2
    simpa only [add_mul] using add_le_add
      (mul_le_mul_of_nonneg_left hgradientSq hgradientConstant)
      (mul_le_mul_of_nonneg_left hvalueSq hvalueConstant)
  have htotalMass : sourceMeasure.real univ ≤ massBound * radius ^ (1 + beta) := by
    simpa only [sourceMeasure, measureReal_def, Measure.restrict_apply_univ] using
      (ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ massBound * radius ^ (1 + beta)) hmass)
  have hupper := dirichlet_upper_bound_of_weighted_sobolev center radius coefficient hmeasurable
    coefficientBound hcoefficientBound ellipticity hellipticity hcoercive sourceMeasure hsourceAC
    (gradientConstant + valueConstant) (add_nonneg hgradientConstant hvalueConstant) hactualTrace
    localSobolevConstant power (massBound * radius ^ (1 + beta)) hlocalSobolevConstant hpower
    (by positivity) htotalMass hlocalSobolev function hequation
  have hscale : heightFactor * localSobolevConstant ^ (2 / power) *
      (massBound * radius ^ (1 + beta)) ^ (1 - 2 / power) = constant * radius ^ beta := by
    dsimp only [localSobolevConstant, constant]
    calc
      _ = heightFactor * ((sobolevConstant * massBound * radius ^ (1 + beta - power / 2)) ^
          (2 / power) * (massBound * radius ^ (1 + beta)) ^ (1 - 2 / power)) := by ring
      _ = _ := by
        rw [morrey_stampacchia_coefficient_scale sobolevConstant massBound radius beta power
          hsobolevConstant hmassBound hradius (by linarith)]
        ring
  have hnonnegative := dirichlet_nonnegative_of_positive_source center radius coefficient
    hmeasurable coefficientBound hcoefficientBound ellipticity hellipticity hcoercive
    sourceMeasure hsourceAC function hequation
  refine ⟨function, hequation, ?_⟩
  have hupperBound := hupper.2.2
  change ∀ᵐ point ∂volume.restrict (ball center radius),
    H1Graph.fnL function.val point ≤ heightFactor * localSobolevConstant ^ (2 / power) *
      (massBound * radius ^ (1 + beta)) ^ (1 - 2 / power) at hupperBound
  rw [hscale] at hupperBound
  exact hnonnegative.and hupperBound

theorem exists_common_small_morrey_corrector_radius
    (commonRadius massCoefficient beta ellipticity error : ℝ)
    (hcommonRadius : 0 < commonRadius) (hmassCoefficient : 0 ≤ massCoefficient)
    (hbeta : 0 < beta) (hellipticity : 0 < ellipticity) (herror : 0 < error) :
    ∃ radius > 0, radius ≤ 1 ∧ 2 * radius ≤ commonRadius ∧
      ∀ (center : EuclideanSpace ℝ (Fin 3))
        (measure : Measure (EuclideanSpace ℝ (Fin 3))) [SFinite measure],
        measure ≪ volume →
        (∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
          measure (closedBall point size) ≤ ENNReal.ofReal (massCoefficient * size ^ (1 + beta))) →
        ∀ (coefficient : EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
          AEStronglyMeasurable coefficient (volume.restrict (ball center radius)) →
          ∀ coefficientBound : ℝ,
            (∀ᵐ point ∂volume.restrict (ball center radius), ‖coefficient point‖ ≤ coefficientBound) →
            (∀ᵐ point ∂volume.restrict (ball center radius),
              ∀ vector : EuclideanSpace ℝ (Fin 3), ellipticity * ‖vector‖ ^ (2 : ℕ) ≤
                inner ℝ (coefficient point vector) vector) →
            ∃ function : H1Graph.H01 volume (ball center radius),
              (∀ test : H1Graph.H01 volume (ball center radius),
                (∫ point in ball center radius,
                  inner ℝ (coefficient point (H1Graph.gradL function.val point))
                    (H1Graph.gradL test.val point)) =
                  ∫ point in ball center radius, H1Graph.fnL test.val point ∂measure) ∧
              (∀ᵐ point ∂volume.restrict (ball center radius),
                0 ≤ H1Graph.fnL function.val point ∧ H1Graph.fnL function.val point ≤ error) := by
  obtain ⟨constant, hconstant, hcorrector⟩ := exists_common_bounded_morrey_corrector
    commonRadius massCoefficient beta ellipticity hcommonRadius hmassCoefficient hbeta hellipticity
  let baseRadius := min 1 (commonRadius / 2)
  let radii := fun index : ℕ => baseRadius * (1 / 2 : ℝ) ^ index
  have hbaseRadius : 0 < baseRadius := lt_min zero_lt_one (half_pos hcommonRadius)
  have hradii : Tendsto radii atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul baseRadius
  have hsmallness : Tendsto (fun index => constant * (radii index) ^ beta) atTop (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 beta (Or.inr hbeta.le)).tendsto.comp hradii).const_mul constant
    simpa only [Real.zero_rpow hbeta.ne', mul_zero, Function.comp_apply] using h
  obtain ⟨index, hindex⟩ := ((tendsto_order.mp hsmallness).2 error herror).exists
  have hradius : 0 < radii index := by dsimp only [radii]; positivity
  have hupper : radii index ≤ baseRadius := by
    have hpower := pow_le_one₀ (n := index) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
    simpa only [radii, mul_one] using mul_le_mul_of_nonneg_left hpower hbaseRadius.le
  have hunit : radii index ≤ 1 := hupper.trans (min_le_left _ _)
  have hsmall : 2 * radii index ≤ commonRadius := by
    have h := hupper.trans (min_le_right _ _)
    linarith
  refine ⟨radii index, hradius, hunit, hsmall, ?_⟩
  intro center measure hfinite habsolutelyContinuous hmorrey coefficient hmeasurable coefficientBound
    hcoefficientBound hcoercive
  obtain ⟨function, hequation, hbound⟩ := hcorrector center (radii index) hradius hunit hsmall measure
    habsolutelyContinuous hmorrey coefficient hmeasurable coefficientBound hcoefficientBound hcoercive
  refine ⟨function, hequation, ?_⟩
  filter_upwards [hbound] with point hpoint
  exact ⟨hpoint.1, hpoint.2.trans hindex.le⟩

end

end JSPPenrose
