module

public import JSPPenrose.AffineMeasureScaling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
The L6 norm of a divergence forcing after spatial dilation in dimension
three scales by the square root of the spatial scale.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

theorem six_norm_positive_dilation
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (center : EuclideanSpace ℝ (Fin 3)) {scale : ℝ} (hscale : 0 < scale)
    (region : Set (EuclideanSpace ℝ (Fin 3)))
    (function : EuclideanSpace ℝ (Fin 3) → V)
    (hfunction : MemLp function 6 (volume.restrict (positiveAffineEquiv center hscale '' region))) :
    (eLpNorm (fun point => scale • function (positiveAffineEquiv center hscale point)) 6
        (volume.restrict region)).toReal =
      scale ^ (1 / 2 : ℝ) *
        (eLpNorm function 6 (volume.restrict (positiveAffineEquiv center hscale '' region))).toReal := by
  have hraw := eLpNorm_comp_positiveAffineEquiv volume center hscale region function 6
    (by norm_num) hfunction.aestronglyMeasurable
  have hscaled : eLpNorm (fun point => scale • function (positiveAffineEquiv center hscale point)) 6
        (volume.restrict region) = ENNReal.ofReal scale *
        eLpNorm (function ∘ positiveAffineEquiv center hscale) 6 (volume.restrict region) := by
    have hpointwise : (fun point => scale • function (positiveAffineEquiv center hscale point)) =
        (scale • (function ∘ positiveAffineEquiv center hscale) : EuclideanSpace ℝ (Fin 3) → V) := rfl
    rw [hpointwise, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hscale]
  rw [hscaled, hraw, ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
  simp only [finrank_euclideanSpace_fin, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hscale.le,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hscale.le _))]
  have hpower : ((scale ^ 3)⁻¹) ^ ((6 : ℝ)⁻¹) = scale ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_natCast scale 3, ← Real.rpow_mul hscale.le]
    norm_num
  have hfactor : scale * ((scale ^ 3)⁻¹) ^ ((6 : ℝ)⁻¹) = scale ^ (1 / 2 : ℝ) := by
    calc
      _ = scale ^ (1 : ℝ) * scale ^ (-1 / 2 : ℝ) := by rw [Real.rpow_one, hpower]
      _ = scale ^ ((1 : ℝ) + (-1 / 2 : ℝ)) := (Real.rpow_add hscale _ _).symm
      _ = _ := by norm_num
  rw [← mul_assoc, hfactor]

theorem six_norm_bound_after_dilation
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (center : EuclideanSpace ℝ (Fin 3)) {scale : ℝ} (hscale : 0 < scale)
    (region : Set (EuclideanSpace ℝ (Fin 3)))
    (function : EuclideanSpace ℝ (Fin 3) → V)
    (hfunction : MemLp function 6 (volume.restrict (positiveAffineEquiv center hscale '' region)))
    (dilated : Lp V 2 (volume.restrict region))
    (hdilated : dilated =ᵐ[volume.restrict region]
      fun point => scale • function (positiveAffineEquiv center hscale point)) :
    MemLp dilated 6 (volume.restrict region) ∧
      (eLpNorm dilated 6 (volume.restrict region)).toReal = scale ^ (1 / 2 : ℝ) *
        (eLpNorm function 6 (volume.restrict (positiveAffineEquiv center hscale '' region))).toReal := by
  refine ⟨?_, ?_⟩
  · have hscaled : MemLp (fun point => scale • function (positiveAffineEquiv center hscale point))
        6 (volume.restrict region) := by
      have hpointwise : (fun point => scale • function (positiveAffineEquiv center hscale point)) =
          (scale • (function ∘ positiveAffineEquiv center hscale) : EuclideanSpace ℝ (Fin 3) → V) := rfl
      rw [hpointwise]
      exact (memLp_comp_positiveAffineEquiv volume center hscale region hfunction).const_smul scale
    exact hscaled.ae_eq hdilated.symm
  · rw [eLpNorm_congr_ae hdilated]
    exact six_norm_positive_dilation center hscale region function hfunction

end

end JSPPenrose
