module

public import JSPPenrose.MorreyBoundedCorrector
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The actual bounded positive-source Dirichlet correction has radius-scaled energy. -/

@[expose] public section

namespace JSPPenrose

noncomputable section
set_option maxHeartbeats 1400000

open Filter MeasureTheory Metric Set EllipticPdes
open scoped ENNReal RealInnerProductSpace Topology

theorem positive_morrey_corrector_energy
    (center : EuclideanSpace ℝ (Fin 3)) (radius : ℝ)
    (measure : Measure (EuclideanSpace ℝ (Fin 3))) [IsFiniteMeasure measure]
    (habsolutelyContinuous : measure ≪ volume.restrict (ball center radius))
    (function : H1Graph.H01 volume (ball center radius))
    (bound : ℝ) (_hbound : 0 ≤ bound)
    (hfunction : ∀ᵐ point ∂volume.restrict (ball center radius),
      0 ≤ H1Graph.fnL function.val point ∧ H1Graph.fnL function.val point ≤ bound)
    (hequation : (∫ point in ball center radius, ‖H1Graph.gradL function.val point‖ ^ 2) =
      ∫ point, H1Graph.fnL function.val point ∂measure) :
    ‖H1Graph.gradL function.val‖ ^ 2 ≤ bound * measure.real univ := by
  have hsourceBound : ∀ᵐ point ∂measure, 0 ≤ H1Graph.fnL function.val point ∧
      H1Graph.fnL function.val point ≤ bound := habsolutelyContinuous.ae_le hfunction
  have hnorm : ‖H1Graph.gradL function.val‖ ^ 2 =
      ∫ point in ball center radius, ‖H1Graph.gradL function.val point‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [hnorm, hequation]
  calc
    _ ≤ ∫ _point, bound ∂measure := integral_mono_of_nonneg
      (hsourceBound.mono fun _ hp => hp.1) (integrable_const bound)
      (hsourceBound.mono fun _ hp => hp.2)
    _ = bound * measure.real univ := by
      rw [integral_const]
      simp only [smul_eq_mul, mul_comm]

theorem exists_uniform_positive_morrey_corrector_energy
    (commonRadius massCoefficient beta : ℝ)
    (hcommonRadius : 0 < commonRadius) (hmassCoefficient : 0 ≤ massCoefficient)
    (hbeta : 0 < beta) :
    ∃ constant > (0 : ℝ),
      ∀ (center : EuclideanSpace ℝ (Fin 3)) (radius : ℝ),
        0 < radius → radius ≤ 1 → 2 * radius ≤ commonRadius →
      ∀ (measure : Measure (EuclideanSpace ℝ (Fin 3))) [SFinite measure],
        measure ≪ volume →
        (∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
          measure (closedBall point size) ≤ ENNReal.ofReal (massCoefficient * size ^ (1 + beta))) →
        ∃ function : H1Graph.H01 volume (ball center radius),
          (∀ test : H1Graph.H01 volume (ball center radius),
            (∫ point in ball center radius,
              inner ℝ (H1Graph.gradL function.val point) (H1Graph.gradL test.val point)) =
                ∫ point in ball center radius, H1Graph.fnL test.val point ∂measure) ∧
          (∀ᵐ point ∂volume.restrict (ball center radius),
            0 ≤ H1Graph.fnL function.val point ∧
              H1Graph.fnL function.val point ≤ constant * radius ^ beta) ∧
          ‖H1Graph.gradL function.val‖ ^ 2 ≤
            (constant * massCoefficient) * radius ^ (1 + 2 * beta) := by
  obtain ⟨constant, hconstant, hcorrector⟩ :=
    exists_common_bounded_morrey_corrector commonRadius massCoefficient beta 1
      hcommonRadius hmassCoefficient hbeta (by norm_num)
  refine ⟨constant, hconstant, ?_⟩
  intro center radius hradius hunit hsmall measure hfinite habsolutelyContinuous hmorrey
  obtain ⟨function, hequation, hfunction⟩ := hcorrector center radius hradius hunit hsmall
    measure habsolutelyContinuous hmorrey
    (fun _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
    aestronglyMeasurable_const 1
    (Eventually.of_forall fun _ => by simp)
    (Eventually.of_forall fun _ vector => by
      simp only [ContinuousLinearMap.id_apply, one_mul, real_inner_self_eq_norm_sq, le_refl])
  have hweak (test : H1Graph.H01 volume (ball center radius)) :
      (∫ point in ball center radius,
        inner ℝ (H1Graph.gradL function.val point) (H1Graph.gradL test.val point)) =
          ∫ point in ball center radius, H1Graph.fnL test.val point ∂measure := by
    simpa only [ContinuousLinearMap.id_apply] using hequation test
  have hmass : measure (ball center radius) ≤ ENNReal.ofReal (massCoefficient * radius ^ (1 + beta)) :=
    (measure_mono ball_subset_closedBall).trans
      (hmorrey center (mem_ball_self hradius) radius hradius (by linarith))
  let sourceMeasure := measure.restrict (ball center radius)
  let : IsFiniteMeasure sourceMeasure :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmass)
  have hsourceAC : sourceMeasure ≪ volume.restrict (ball center radius) :=
    habsolutelyContinuous.restrict _
  have henergy := positive_morrey_corrector_energy center radius sourceMeasure hsourceAC
    function (constant * radius ^ beta) (by positivity) hfunction
    (by simpa only [real_inner_self_eq_norm_sq] using hweak function)
  have hmassReal : sourceMeasure.real univ ≤ massCoefficient * radius ^ (1 + beta) := by
    simpa only [sourceMeasure, Measure.real, Measure.restrict_apply_univ] using!
      ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ massCoefficient * radius ^ (1 + beta)) hmass
  refine ⟨function, hweak, hfunction, henergy.trans ?_⟩
  calc
    (constant * radius ^ beta) * sourceMeasure.real univ ≤
        (constant * radius ^ beta) * (massCoefficient * radius ^ (1 + beta)) :=
      mul_le_mul_of_nonneg_left hmassReal (by positivity)
    _ = (constant * massCoefficient) * radius ^ (1 + 2 * beta) := by
      have hpower : radius ^ beta * radius ^ (1 + beta) = radius ^ (1 + 2 * beta) := by
        rw [← Real.rpow_add hradius]
        congr 1
        ring
      rw [show (constant * radius ^ beta) * (massCoefficient * radius ^ (1 + beta)) =
        (constant * massCoefficient) * (radius ^ beta * radius ^ (1 + beta)) by ring, hpower]

theorem integral_inner_gradient_sub
    {region : Set (EuclideanSpace ℝ (Fin 3))}
    (first second test : H1Graph.H01 volume region) :
    (∫ point in region, inner ℝ (H1Graph.gradL (first - second).val point)
      (H1Graph.gradL test.val point)) =
      (∫ point in region, inner ℝ (H1Graph.gradL first.val point) (H1Graph.gradL test.val point)) -
        ∫ point in region, inner ℝ (H1Graph.gradL second.val point) (H1Graph.gradL test.val point) := by
  have hfirst := L2.integrable_inner (𝕜 := ℝ) (H1Graph.gradL first.val) (H1Graph.gradL test.val)
  have hsecond := L2.integrable_inner (𝕜 := ℝ) (H1Graph.gradL second.val) (H1Graph.gradL test.val)
  rw [← integral_sub hfirst hsecond]
  apply integral_congr_ae
  have hgradient : H1Graph.gradL (first - second).val =
      H1Graph.gradL first.val - H1Graph.gradL second.val := by
    simp only [Submodule.coe_sub, map_sub]
  rw [hgradient]
  filter_upwards [Lp.coeFn_sub (H1Graph.gradL first.val) (H1Graph.gradL second.val)] with point hp
  rw [hp, Pi.sub_apply, inner_sub_left]

theorem exists_uniform_signed_morrey_corrector_energy
    (commonRadius massCoefficient beta : ℝ)
    (hcommonRadius : 0 < commonRadius) (hmassCoefficient : 0 ≤ massCoefficient)
    (hbeta : 0 < beta) :
    ∃ constant > (0 : ℝ),
      ∀ (center : EuclideanSpace ℝ (Fin 3)) (radius : ℝ),
        0 < radius → radius ≤ 1 → 2 * radius ≤ commonRadius →
      ∀ (positive negative : Measure (EuclideanSpace ℝ (Fin 3))) [SFinite positive] [SFinite negative],
        positive ≪ volume → negative ≪ volume →
        (∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
          positive (closedBall point size) ≤ ENNReal.ofReal (massCoefficient * size ^ (1 + beta))) →
        (∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
          negative (closedBall point size) ≤ ENNReal.ofReal (massCoefficient * size ^ (1 + beta))) →
        ∃ function : H1Graph.H01 volume (ball center radius),
          (∀ test : H1Graph.H01 volume (ball center radius),
            (∫ point in ball center radius,
              inner ℝ (H1Graph.gradL function.val point) (H1Graph.gradL test.val point)) =
                (∫ point in ball center radius, H1Graph.fnL test.val point ∂positive) -
                  ∫ point in ball center radius, H1Graph.fnL test.val point ∂negative) ∧
          (∀ᵐ point ∂volume.restrict (ball center radius),
            |H1Graph.fnL function.val point| ≤ constant * radius ^ beta) ∧
          ‖H1Graph.gradL function.val‖ ^ 2 ≤
            (constant * massCoefficient) * radius ^ (1 + 2 * beta) := by
  obtain ⟨constant, hconstant, hcorrector⟩ :=
    exists_uniform_positive_morrey_corrector_energy commonRadius massCoefficient beta
      hcommonRadius hmassCoefficient hbeta
  refine ⟨4 * constant, by positivity, ?_⟩
  intro center radius hradius hunit hsmall positive negative hpositiveFinite hnegativeFinite
    hpositiveAC hnegativeAC hpositiveMorrey hnegativeMorrey
  obtain ⟨first, hfirst, hfirstBound, hfirstEnergy⟩ :=
    hcorrector center radius hradius hunit hsmall positive hpositiveAC hpositiveMorrey
  obtain ⟨second, hsecond, hsecondBound, hsecondEnergy⟩ :=
    hcorrector center radius hradius hunit hsmall negative hnegativeAC hnegativeMorrey
  refine ⟨first - second, ?_, ?_, ?_⟩
  · intro test
    rw [integral_inner_gradient_sub, hfirst test, hsecond test]
  · have hvalue : H1Graph.fnL (first - second).val = H1Graph.fnL first.val - H1Graph.fnL second.val := by
      simp only [Submodule.coe_sub, map_sub]
    rw [hvalue]
    filter_upwards [hfirstBound, hsecondBound,
      Lp.coeFn_sub (H1Graph.fnL first.val) (H1Graph.fnL second.val)] with point hp hn heq
    rw [heq, Pi.sub_apply]
    rw [abs_le]
    constructor <;> nlinarith [Real.rpow_nonneg hradius.le beta]
  · have hgradient : H1Graph.gradL (first - second).val =
        H1Graph.gradL first.val - H1Graph.gradL second.val := by
      simp only [Submodule.coe_sub, map_sub]
    rw [hgradient]
    have htriangle := norm_sub_le (H1Graph.gradL first.val) (H1Graph.gradL second.val)
    have hcross := sq_nonneg (‖H1Graph.gradL first.val‖ - ‖H1Graph.gradL second.val‖)
    have hnorm := norm_nonneg (H1Graph.gradL first.val - H1Graph.gradL second.val)
    have hsum := add_nonneg (norm_nonneg (H1Graph.gradL first.val)) (norm_nonneg (H1Graph.gradL second.val))
    have hsquare := (sq_le_sq₀ hnorm hsum).mpr htriangle
    nlinarith

end

end JSPPenrose
