module

public import JSPPenrose.HessianMeanEnergy
public import JSPPenrose.AffineBallIntegrals

/-!
Normalized Hessian mean and excess on concentric closed balls. Their
squares add to the mean Hessian energy, and nested means differ by at
most the outer excess with the explicit volume-ratio factor.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

def hessianRmsExcess (function : SpatialPoint → ℝ) (region : Set SpatialPoint) : ℝ :=
  Real.sqrt (hessianMeanEnergy function region / volume.real region)

theorem hessianMeanEnergy_nonnegative (function : SpatialPoint → ℝ) (region : Set SpatialPoint) :
    0 ≤ hessianMeanEnergy function region :=
  integral_nonneg fun point => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem hessianRmsExcess_nonnegative (function : SpatialPoint → ℝ) (region : Set SpatialPoint) :
    0 ≤ hessianRmsExcess function region := Real.sqrt_nonneg _

theorem hessianRmsExcess_square (function : SpatialPoint → ℝ) (region : Set SpatialPoint) :
    hessianRmsExcess function region ^ 2 = hessianMeanEnergy function region / volume.real region :=
  Real.sq_sqrt (div_nonneg (hessianMeanEnergy_nonnegative function region) ENNReal.toReal_nonneg)

theorem hessianRmsExcess_square_mul_volume (function : SpatialPoint → ℝ) (region : Set SpatialPoint)
    (hvolume : 0 < volume.real region) :
    hessianRmsExcess function region ^ 2 * volume.real region = hessianMeanEnergy function region := by
  rw [hessianRmsExcess_square, div_mul_cancel₀ _ hvolume.ne']

theorem hessianMeanEnergy_eq_rms_mul_volume (function : SpatialPoint → ℝ) (region : Set SpatialPoint)
    (hvolume : 0 < volume.real region) :
    hessianMeanEnergy function region = hessianRmsExcess function region ^ 2 * volume.real region :=
  (hessianRmsExcess_square_mul_volume function region hvolume).symm

theorem normalized_hessian_energy_decomposition
    (function : SpatialPoint → ℝ) (region : Set SpatialPoint)
    [IsFiniteMeasure (volume.restrict region)] (hvolume : 0 < volume.real region)
    (hfunction : MemLp (frobeniusHessian function) 2 (volume.restrict region)) :
    (∫ point in region, hessianSquare function point) / volume.real region =
      hessianRmsExcess function region ^ 2 + ‖hessianMean function region‖ ^ 2 := by
  rw [hessian_energy_decomposition function region hfunction, add_div,
    hessianRmsExcess_square, mul_div_cancel_left₀ _ hvolume.ne']

theorem hessian_energy_eq_normalized_mul_volume
    (function : SpatialPoint → ℝ) (region : Set SpatialPoint)
    [IsFiniteMeasure (volume.restrict region)] (hvolume : 0 < volume.real region)
    (hfunction : MemLp (frobeniusHessian function) 2 (volume.restrict region)) :
    (∫ point in region, hessianSquare function point) =
      (hessianRmsExcess function region ^ 2 + ‖hessianMean function region‖ ^ 2) * volume.real region := by
  rw [hessian_energy_decomposition function region hfunction,
    hessianMeanEnergy_eq_rms_mul_volume function region hvolume]
  ring

theorem volume_real_closedBall_affine (center : SpatialPoint) {scale : ℝ}
    (hscale : 0 < scale) (radius : ℝ) :
    volume.real (closedBall center (scale * radius)) =
      scale ^ 3 * volume.real (closedBall (0 : SpatialPoint) radius) := by
  simp only [measureReal_def]
  rw [volume_closedBall_affine_rescale center hscale radius, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hscale.le]

theorem hessian_mean_increment_of_volume_ratio
    (function : SpatialPoint → ℝ) {inner outer : Set SpatialPoint} (hsubset : inner ⊆ outer)
    [IsFiniteMeasure (volume.restrict inner)] [IsFiniteMeasure (volume.restrict outer)]
    (hinnerVolume : 0 < volume.real inner)
    (houterVolume : 0 < volume.real outer)
    (hfunction : MemLp (frobeniusHessian function) 2 (volume.restrict outer))
    (factor : ℝ) (hfactor : 0 ≤ factor)
    (hvolumeRatio : volume.real outer = factor ^ 2 * volume.real inner) :
    ‖hessianMean function inner‖ ≤
      ‖hessianMean function outer‖ + factor * hessianRmsExcess function outer := by
  have hincrement := hessian_mean_increment_sq_le function hsubset hfunction
  have herror := hessianRmsExcess_square_mul_volume function outer houterVolume
  have hsquare : ‖hessianMean function inner - hessianMean function outer‖ ^ 2 ≤
      (factor * hessianRmsExcess function outer) ^ 2 := by
    apply (mul_le_mul_iff_right₀ hinnerVolume).mp
    rw [mul_pow]
    calc
      _ ≤ hessianMeanEnergy function outer := hincrement
      _ = hessianRmsExcess function outer ^ 2 * volume.real outer := herror.symm
      _ = _ := by rw [hvolumeRatio]; ring
  have hnorm : ‖hessianMean function inner - hessianMean function outer‖ ≤
      factor * hessianRmsExcess function outer :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hfactor (hessianRmsExcess_nonnegative function outer))).mp hsquare
  have htriangle := norm_add_le (hessianMean function inner - hessianMean function outer)
    (hessianMean function outer)
  rw [sub_add_cancel] at htriangle
  linarith

end

end JSPPenrose.CompactFlatHessian
