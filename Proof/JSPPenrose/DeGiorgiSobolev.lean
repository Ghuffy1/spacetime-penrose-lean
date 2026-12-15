module

public import JSPPenrose.NonlinearEvansEnergy
public import EllipticPdes.Embedding.H01Sobolev
public import EllipticPdes.Existence.DivFormMaximumTransport

/-!
The three-dimensional Sobolev and measurable-set Holder estimates
needed for level-set iteration, on the actual H01 graph space.
-/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace ENNReal NNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NonlinearEvans

theorem h01_six_bound {region : Set (EuclideanSpace ℝ (Fin 3))}
    (hregion : MeasurableSet region) (function : H01 region) :
    MemLp ((function : H1amb region) 0) 6 (volume.restrict region) ∧
      (eLpNorm ((function : H1amb region) 0) 6 (volume.restrict region)).toReal ≤
        (sobolevConst 3 : ℝ) * ∑ index : Fin 3, ‖(function : H1amb region) index.succ‖ := by
  have hbound := eLpNorm_le_of_mem_H01 (p' := (6 : ℝ≥0)) hregion (by norm_num : 0 < 3)
    (by norm_num : (6 : ℝ)⁻¹ = ((2 : ℝ≥0) : ℝ)⁻¹ - (3 : ℝ)⁻¹) function.property
  refine ⟨memLp_of_mem_H01 hbound, ?_⟩
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  calc
    _ ≤ (sobolevConst 3 : ℝ≥0∞) * ∑ index : Fin 3, ‖(function : H1amb region) index.succ‖ₑ := hbound
    _ = ENNReal.ofReal ((sobolevConst 3 : ℝ) *
        ∑ index : Fin 3, ‖(function : H1amb region) index.succ‖) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_sum_of_nonneg (fun index _ => norm_nonneg _)]
      congr 1
      apply Finset.sum_congr rfl
      intro index _
      exact (ofReal_norm _).symm

theorem h01_six_squared_bound {region : Set (EuclideanSpace ℝ (Fin 3))}
    (hregion : MeasurableSet region) (function : H01 region) :
    (eLpNorm ((function : H1amb region) 0) 6 (volume.restrict region)).toReal ^ 2 ≤
      3 * (sobolevConst 3 : ℝ) ^ 2 *
        (∑ index : Fin 3, ‖(function : H1amb region) index.succ‖ ^ 2) := by
  have hnorm := (h01_six_bound hregion function).2
  have hsquare := (sq_le_sq₀ ENNReal.toReal_nonneg (by positivity)).mpr hnorm
  have hsum := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun index : Fin 3 => ‖(function : H1amb region) index.succ‖) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hsum
  have hweighted := mul_le_mul_of_nonneg_left hsum (sq_nonneg (sobolevConst 3 : ℝ))
  nlinarith

theorem squared_integral_le_six_measure
    {X : Type*} [MeasurableSpace X] (measure : Measure X) [IsFiniteMeasure measure]
    (function : X → ℝ) (hfunction : MemLp function 6 measure) (region : Set X) :
    (eLpNorm function 2 (measure.restrict region)).toReal ^ 2 ≤
      (eLpNorm function 6 measure).toReal ^ 2 * (measure region).toReal ^ (2 / 3 : ℝ) := by
  have hholder := EllipticPdes.toReal_eLpNorm_restrict_le hfunction.aestronglyMeasurable
    (by norm_num : (2 : ℝ≥0) ≤ 6) hfunction.eLpNorm_lt_top.ne region
  norm_num at hholder
  have hsquare := (sq_le_sq₀ ENNReal.toReal_nonneg (by positivity)).mpr hholder
  have hpower : ((measure region).toReal ^ (1 / 3 : ℝ)) ^ 2 =
      (measure region).toReal ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
  simpa only [mul_pow, hpower] using hsquare


theorem h01_six_vector_gradient_bound {region : Set (EuclideanSpace ℝ (Fin 3))}
    (hregion : MeasurableSet region) (function : H01 region) :
    (eLpNorm ((function : H1amb region) 0) 6 (volume.restrict region)).toReal ^ 2 ≤
      3 * (sobolevConst 3 : ℝ) ^ 2 *
        (∫ point in region, ‖vectorOfClasses
          (fun index => (function : H1amb region) index.succ) point‖ ^ 2) := by
  have hnorm : (∫ point in region, ‖vectorOfClasses
      (fun index => (function : H1amb region) index.succ) point‖ ^ 2) =
      ∑ index : Fin 3, ‖(function : H1amb region) index.succ‖ ^ 2 := by
    calc
      _ = inner ℝ (vectorOfClasses (fun index => (function : H1amb region) index.succ))
          (vectorOfClasses (fun index => (function : H1amb region) index.succ)) := by
        rw [L2.inner_def]
        apply integral_congr_ae
        exact Eventually.of_forall fun point => (real_inner_self_eq_norm_sq _).symm
      _ = _ := by rw [vectorOfClasses_inner]; simp only [real_inner_self_eq_norm_sq]
  rw [hnorm]
  exact h01_six_squared_bound hregion function

theorem squared_integral_le_p_measure
    {X : Type*} [MeasurableSpace X] (measure : Measure X) [IsFiniteMeasure measure]
    (function : X → ℝ) (exponent : ℝ≥0) (hexponent : 2 ≤ exponent)
    (hfunction : MemLp function exponent measure) (region : Set X) :
    (eLpNorm function 2 (measure.restrict region)).toReal ^ 2 ≤
      (eLpNorm function exponent measure).toReal ^ 2 *
        (measure region).toReal ^ (1 - 2 / (exponent : ℝ)) := by
  have hholder := EllipticPdes.toReal_eLpNorm_restrict_le hfunction.aestronglyMeasurable
    hexponent hfunction.eLpNorm_lt_top.ne region
  have hsquare := (sq_le_sq₀ ENNReal.toReal_nonneg (by positivity)).mpr hholder
  have hpower : ((measure region).toReal ^ (1 / 2 - 1 / (exponent : ℝ))) ^ 2 =
      (measure region).toReal ^ (1 - 2 / (exponent : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    congr 1
    ring
  simpa only [mul_pow, hpower] using hsquare


theorem superlevel_gap_measure
    {X : Type*} [MeasurableSpace X] (measure : Measure X) [IsFiniteMeasure measure]
    (function : X → ℝ) (hfunction : MemLp function 2 measure)
    (level higher : ℝ) (hgap : level < higher) (region : Set X) (hregion : MeasurableSet region) :
    (higher - level) ^ 2 * (measure (region ∩ {point | higher < function point})).toReal ≤
      ∫ point in region, max (function point - level) 0 ^ 2 ∂measure := by
  have htruncation : MemLp (fun point => max (function point - level) 0) 2 measure :=
    (hfunction.sub (memLp_const level)).pos_part
  have hint := htruncation.integrable_sq
  let superlevel := region ∩ {point | higher < function point}
  have hlower : ∀ point ∈ superlevel,
      1 ≤ ((higher - level) ^ 2)⁻¹ * max (function point - level) 0 ^ 2 := by
    intro point hpoint
    have hpointValue : higher < function point := hpoint.2
    have hpositive : 0 < higher - level := sub_pos.mpr hgap
    have hmax : higher - level ≤ max (function point - level) 0 :=
      (by linarith : higher - level ≤ function point - level).trans (le_max_left _ _)
    have hsquare := (sq_le_sq₀ hpositive.le (le_max_right _ _)).mpr hmax
    exact (le_inv_mul_iff₀ (sq_pos_of_pos hpositive)).mpr (by simpa only [mul_one] using hsquare)
  have hmeas := (hint.mono_measure (Measure.restrict_le_self (s := region))).const_mul
    ((higher - level) ^ 2)⁻¹
  have hbound := hmeas.measure_le_integral
    (Eventually.of_forall fun point => mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)) hlower
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [integral_const_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  have hsub : (measure.restrict region) superlevel = measure superlevel := by
    rw [Measure.restrict_apply' hregion]
    congr 1
    dsimp only [superlevel]
    ext point
    simp
  rw [hsub] at hreal
  have hpositive : 0 < (higher - level) ^ 2 := sq_pos_of_pos (sub_pos.mpr hgap)
  have hresult := mul_le_mul_of_nonneg_left hreal hpositive.le
  dsimp only [superlevel] at hresult
  simpa only [← mul_assoc, mul_inv_cancel₀ hpositive.ne', one_mul] using hresult

end

end JSPPenrose.DeGiorgi
