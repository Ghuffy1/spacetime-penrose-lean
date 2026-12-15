module

public import ActualAxialMorrey

/-! Bounded scalar forcing preserves a common Morrey bound for the actual axial Hessian row. -/

@[expose] public section

namespace JSPPenrose.FixedAxis

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity
open JSPPenrose.NonlinearEvans

theorem exists_uniform_fixed_axis_laplacian_morrey
    (center : EuclideanSpace ℝ (Fin 3)) (radius lower size sourceBound : ℝ)
    (hradius : 0 < radius) (hlower : 0 < lower) (hsize : 0 ≤ size) (hsourceBound : 0 ≤ sourceBound) :
    ∃ exponent : ℝ, 0 < exponent ∧ exponent ≤ 1 ∧ ∃ constant ≥ (0 : ℝ),
      ∀ (function : EuclideanSpace ℝ (Fin 3) → ℝ)
      (first : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
      (second : Fin 3 → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
      EllipticPdes.HasWeakFDerivOn ⟨ball center radius, isOpen_ball⟩
        function (EllipticPdes.Embedding.gradCLM first) volume →
      (∀ row, EllipticPdes.HasWeakFDerivOn ⟨ball center radius, isOpen_ball⟩
        (first row) (second row) volume) →
      ∀ (hfirstLp : ∀ row, MemLp (first row) 2 (volume.restrict (ball center radius))),
      (∀ row column, MemLp (fun point => second row point (EuclideanSpace.single column 1))
        2 (volume.restrict (ball center radius))) →
      ∀ (axis : Fin 3) (coefficient scalarSource : SpatialPoint → ℝ),
      AEStronglyMeasurable coefficient (volume.restrict (ball center radius)) →
      (∀ᵐ point ∂volume.restrict (ball center radius),
        lower ≤ coefficient point ∧ coefficient point ≤ 1) →
      AEStronglyMeasurable scalarSource (volume.restrict (ball center radius)) →
      (∀ᵐ point ∂volume.restrict (ball center radius), |scalarSource point| ≤ sourceBound) →
      (∀ᵐ point ∂volume.restrict (ball center radius),
        (∑ row, second row point (EuclideanSpace.single row 1)) +
          (coefficient point - 1) * second axis point (EuclideanSpace.single axis 1) = scalarSource point) →
      ‖(hfirstLp axis).toLp (first axis)‖ ≤ size →
      ∀ point ∈ ball center (radius / 8), ∀ scale : ℝ, 0 < scale → scale ≤ min (radius / 16) 1 →
        (∫ other in ball point scale,
          (∑ row : Fin 3, second row other (EuclideanSpace.single row 1)) ^ 2) ≤
            constant * scale ^ (1 + 2 * exponent) := by
  obtain ⟨morreyExponent, hmorreyExponent, hmorreyExponentOne, morreyConstant, hmorreyConstant, hmorrey⟩ :=
    exists_uniform_inhomogeneous_hessian_row_morrey center radius lower size sourceBound
      hradius hlower hsize hsourceBound
  let poissonConstant := 2 * morreyConstant + 2 * sourceBound ^ 2 * (Real.pi * 4 / 3)
  refine ⟨morreyExponent, hmorreyExponent, hmorreyExponentOne, poissonConstant, by dsimp [poissonConstant]; positivity, ?_⟩
  intro function first second hfirst hsecond hfirstLp hsecondLp axis coefficient scalarSource
    hcoefficient hrange hsourceMeasurable hsourceBounded hequation haxisNorm point hpoint scale hscale hscaleSmall
  have hsmallOriginal : ball point scale ⊆ ball center radius := by
    apply ball_subset_ball'
    have hd : dist point center < radius / 8 := hpoint
    have hs := hscaleSmall.trans (min_le_left _ _)
    linarith
  let source : SpatialPoint → ℝ := fun other => -(∑ row, second row other (EuclideanSpace.single row 1))
  have hsourceLp : MemLp source 2 (volume.restrict (ball center radius)) :=
    (memLp_finsetSum _ (fun row _ => hsecondLp row row)).neg
  have hsource : source =ᵐ[volume.restrict (ball center radius)]
      fun x => (coefficient x - 1) * second axis x (EuclideanSpace.single axis 1) - scalarSource x := by
    filter_upwards [hequation] with x hx
    dsimp [source]
    linarith
  have hgoal : (∫ other in ball point scale, source other ^ 2) ≤ poissonConstant * scale ^ (1 + 2 * morreyExponent) := by
    have hintegrable (column : SpatialIndex) : Integrable
        (fun other => (second axis other (EuclideanSpace.single column 1)) ^ 2)
        (volume.restrict (ball point scale)) := by
      have hlp := (hsecondLp axis column).mono_measure (Measure.restrict_mono hsmallOriginal le_rfl)
      simpa only [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).mp hlp
    letI : IsFiniteMeasure (volume.restrict (ball point scale)) :=
      isFiniteMeasure_restrict.mpr measure_ball_ne_top
    have hrowEnergy : (∫ other in ball point scale, ∑ column : SpatialIndex,
        (second axis other (EuclideanSpace.single column 1)) ^ 2) ≤
        morreyConstant * scale ^ (1 + 2 * morreyExponent) := by
      exact hmorrey function first second hfirst hsecond hfirstLp hsecondLp axis coefficient scalarSource
        hcoefficient hrange hsourceMeasurable hsourceBounded hequation haxisNorm point hpoint scale hscale hscaleSmall
    have hsourceEnergy : (∫ other in ball point scale, source other ^ 2) ≤
        2 * (∫ other in ball point scale, ∑ column : SpatialIndex,
          (second axis other (EuclideanSpace.single column 1)) ^ 2) +
          2 * sourceBound ^ 2 * volume.real (ball point scale) := by
      calc
        _ ≤ ∫ other in ball point scale,
            2 * (∑ column : SpatialIndex, (second axis other (EuclideanSpace.single column 1)) ^ 2) +
              2 * sourceBound ^ 2 := by
          apply integral_mono_ae (hsourceLp.mono_measure
            (Measure.restrict_mono hsmallOriginal le_rfl)).integrable_sq
            (((integrable_finsetSum _ (fun column _ => hintegrable column)).const_mul 2).add
              (integrable_const _))
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsmallOriginal hsource,
            ae_restrict_of_ae_restrict_of_subset hsmallOriginal hrange,
            ae_restrict_of_ae_restrict_of_subset hsmallOriginal hsourceBounded]
            with other hsourceAt hrangeAt hscalarAt
          rw [hsourceAt]
          have hweight : |coefficient other - 1| ≤ 1 := by
            rw [abs_of_nonpos (sub_nonpos.mpr hrangeAt.2)]
            linarith [hlower.le.trans hrangeAt.1]
          have haxial : ((coefficient other - 1) * second axis other (EuclideanSpace.single axis 1)) ^ 2 ≤
              (second axis other (EuclideanSpace.single axis 1)) ^ 2 := by
            apply sq_le_sq.mpr
            rw [abs_mul]
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hweight
              (abs_nonneg (second axis other (EuclideanSpace.single axis 1)))
          have hscalar : scalarSource other ^ 2 ≤ sourceBound ^ 2 :=
            sq_le_sq.mpr (by simpa only [abs_of_nonneg hsourceBound] using hscalarAt)
          have hrow := Finset.single_le_sum (fun column _ =>
            sq_nonneg (second axis other (EuclideanSpace.single column 1))) (Finset.mem_univ axis)
          simp only [Pi.add_apply]
          nlinarith [sq_nonneg ((coefficient other - 1) * second axis other (EuclideanSpace.single axis 1) +
            scalarSource other)]
        _ = _ := by
          rw [integral_add ((integrable_finsetSum _ (fun column _ => hintegrable column)).const_mul 2)
            (integrable_const _), integral_const_mul, setIntegral_const, smul_eq_mul]
          ring
    have hvolume : volume.real (ball point scale) = scale ^ 3 * (Real.pi * 4 / 3) := by
      simp only [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal hscale.le,
        ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
    have hcubic : scale ^ 3 ≤ scale ^ (1 + 2 * morreyExponent) := by
      rw [← Real.rpow_natCast scale (3 : ℕ)]
      apply Real.rpow_le_rpow_of_exponent_ge hscale (hscaleSmall.trans (min_le_right _ _))
      norm_num
      linarith
    calc
      _ ≤ 2 * (morreyConstant * scale ^ (1 + 2 * morreyExponent)) +
          2 * sourceBound ^ 2 * volume.real (ball point scale) :=
        hsourceEnergy.trans (add_le_add (mul_le_mul_of_nonneg_left hrowEnergy (by norm_num : (0 : ℝ) ≤ 2)) le_rfl)
      _ ≤ 2 * (morreyConstant * scale ^ (1 + 2 * morreyExponent)) +
          2 * sourceBound ^ 2 * ((scale ^ (1 + 2 * morreyExponent)) * (Real.pi * 4 / 3)) := by
        rw [hvolume]
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcubic (by positivity)) (by positivity))
      _ = poissonConstant * scale ^ (1 + 2 * morreyExponent) := by dsimp only [poissonConstant]; ring
  simpa only [source, neg_sq] using hgoal

end

end JSPPenrose.FixedAxis

#print axioms JSPPenrose.FixedAxis.exists_uniform_fixed_axis_laplacian_morrey
