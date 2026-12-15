module

public import JSPPenrose.DilationSourceNorm
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! A bounded vector source contributes linearly in the ball radius after unit-ball normalization. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

theorem bounded_forcing_scaled_six_norm
    (center : EuclideanSpace ℝ (Fin 3)) (radius bound : ℝ)
    (hradius : 0 < radius) (hbound : 0 ≤ bound)
    (field : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hmeasurable : AEStronglyMeasurable field (volume.restrict (ball center radius)))
    (hfield : ∀ᵐ point ∂volume.restrict (ball center radius), ‖field point‖ ≤ bound) :
    MemLp field 6 (volume.restrict (ball center radius)) ∧
      radius ^ (1 / 2 : ℝ) * (eLpNorm field 6 (volume.restrict (ball center radius))).toReal ≤
        (Real.pi * 4 / 3) ^ (1 / 6 : ℝ) * bound * radius := by
  letI : IsFiniteMeasure (volume.restrict (ball center radius)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hmem : MemLp field 6 (volume.restrict (ball center radius)) :=
    MemLp.of_bound hmeasurable bound hfield
  have hnorm : (eLpNorm field 6 (volume.restrict (ball center radius))).toReal ≤
      (volume.real (ball center radius)) ^ (1 / 6 : ℝ) * bound := by
    have h := eLpNorm_le_of_ae_bound (p := 6) hmeasurable hfield
    have hfinite : (volume.restrict (ball center radius)) univ ^ (6 : ℝ≥0∞).toReal⁻¹ *
        ENNReal.ofReal bound ≠ ∞ :=
      ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)) ENNReal.ofReal_ne_top
    have hreal := ENNReal.toReal_mono hfinite h
    simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal hbound, Measure.restrict_apply_univ, measureReal_def, one_div] using hreal
  have hvolume : volume.real (ball center radius) =
      (Real.pi * 4 / 3) * radius ^ (3 : ℕ) := by
    simp only [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hradius.le,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    ring
  have hfactor : radius ^ (1 / 2 : ℝ) *
      (volume.real (ball center radius)) ^ (1 / 6 : ℝ) =
      (Real.pi * 4 / 3) ^ (1 / 6 : ℝ) * radius := by
    rw [hvolume, Real.mul_rpow (by positivity : 0 ≤ Real.pi * 4 / 3) (pow_nonneg hradius.le 3),
      ← Real.rpow_natCast radius 3, ← Real.rpow_mul hradius.le]
    calc
      _ = (Real.pi * 4 / 3) ^ (1 / 6 : ℝ) *
          (radius ^ (1 / 2 : ℝ) * radius ^ ((3 : ℝ) * (1 / 6 : ℝ))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hradius]
        rw [show (1 / 2 : ℝ) + (3 : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one]
  refine ⟨hmem, ?_⟩
  calc
    _ ≤ radius ^ (1 / 2 : ℝ) * ((volume.real (ball center radius)) ^ (1 / 6 : ℝ) * bound) :=
      mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hradius.le _)
    _ = _ := by rw [← mul_assoc, hfactor]; ring

end

end JSPPenrose
