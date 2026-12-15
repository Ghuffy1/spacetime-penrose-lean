module

public import ProfileEstimates.InteriorBochnerCoercivity

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open CoupledWarp ClosedFloorEstimates

def axialCriticalTrace (χ : ℝ) (tensor : CovariantTensor) : ℝ :=
  transverseTrace tensor + χ * tensor 0 0

def axialCriticalEnergy (χ : ℝ) (tensor : CovariantTensor) : ℝ :=
  (tensorNormSq 1 tensor - tensorTrace 1 tensor ^ 2) / 2 +
    axialCriticalTrace χ tensor * tensorTrace 1 tensor

theorem axialCriticalEnergy_parallelogram (χ : ℝ) (K H : CovariantTensor) :
    axialCriticalEnergy χ (K + H) + axialCriticalEnergy χ (-K + H) =
      2 * axialCriticalEnergy χ K + 2 * axialCriticalEnergy χ H := by
  simp only [axialCriticalEnergy, axialCriticalTrace, tensorNormSq_one, tensorTrace_one,
    transverseTrace, Fin.sum_univ_three, Matrix.add_apply, Matrix.neg_apply]
  ring

theorem axialCriticalTrace_square_le (χ : ℝ) (hχ : 0 ≤ χ) (hχ1 : χ ≤ 1)
    (K : CovariantTensor) : axialCriticalTrace χ K ^ 2 ≤ 3 * tensorNormSq 1 K := by
  have hχsq : χ ^ 2 ≤ 1 := by nlinarith only [mul_nonneg hχ (sub_nonneg.mpr hχ1), hχ1]
  have hdiag : K 1 1 ^ 2 + K 2 2 ^ 2 + K 0 0 ^ 2 ≤ tensorNormSq 1 K := by
    simp only [tensorNormSq_one, Fin.sum_univ_three]
    linarith only [sq_nonneg (K 0 1), sq_nonneg (K 0 2), sq_nonneg (K 1 0),
      sq_nonneg (K 1 2), sq_nonneg (K 2 0), sq_nonneg (K 2 1)]
  unfold axialCriticalTrace transverseTrace
  nlinarith only [hdiag, sq_nonneg (K 1 1 - K 2 2), sq_nonneg (K 1 1 - χ * K 0 0),
    sq_nonneg (K 2 2 - χ * K 0 0), mul_le_mul_of_nonneg_right hχsq (sq_nonneg (K 0 0))]

theorem axialCriticalEnergy_le (χ : ℝ) (hχ : 0 ≤ χ) (hχ1 : χ ≤ 1) (K : CovariantTensor) :
    axialCriticalEnergy χ K ≤ 2 * tensorNormSq 1 K := by
  unfold axialCriticalEnergy
  nlinarith only [axialCriticalTrace_square_le χ hχ hχ1 K,
    sq_nonneg (tensorTrace 1 K - axialCriticalTrace χ K)]

private theorem quadratic_eq_axialCriticalEnergy (tensor : CovariantTensor)
    (scale : ℝ) (hscale : 0 < scale) (jet : Input)
    (haxis : ∀ index ≠ (0 : SpatialIndex), jet.2.2.1 index = 0)
    (hcritical : heightCovector 1 scale hscale jet = 0) :
    quadratic 1 tensor scale hscale jet =
      axialCriticalEnergy (axialWeight (profileSlope scale (height 1 scale hscale jet))
        (denominator 1 scale hscale jet)⁻¹) (sumTensor 1 tensor scale hscale jet) := by
  rw [quadratic_at_critical_height 1 tensor scale hscale jet hcritical,
    orthonormal_axial_trace tensor scale hscale jet haxis]
  rfl

/-- The critical Bochner expression for the Hessian controls the energy of
the full tensor. All curvature-tensor losses are explicit and independent of the Hessian. -/
theorem orthonormal_critical_bochner_controls_perturbed_energy
    (K : CovariantTensor) (scale : ℝ) (hscale : 0 < scale) (jet : Input)
    (haxis : ∀ index ≠ (0 : SpatialIndex), jet.2.2.1 index = 0)
    (hK : ∀ i j, K i j = K j i)
    (hH : ∀ i j, jet.2.2.2 i j = jet.2.2.2 j i)
    (hcritical : heightCovector 1 scale hscale jet = 0) :
    let H := sumTensor 1 0 scale hscale jet
    let w := slopeVector 1 scale hscale jet
    let F := traceValue 1 K scale hscale jet
    let Fh := traceValue 1 0 scale hscale jet
    let d := (denominator 1 scale hscale jet)⁻¹
    let t := profileSlope scale (height 1 scale hscale jet) * (1 - d)
    quadratic 1 K scale hscale jet / 4 - (1 + t / 4) * tensorNormSq 1 K -
      t * F ^ 2 / 12 ≤ criticalBochnerTensor H w Fh := by
  let H := sumTensor 1 0 scale hscale jet
  let w := slopeVector 1 scale hscale jet
  let F := traceValue 1 K scale hscale jet
  let Fh := traceValue 1 0 scale hscale jet
  let d := (denominator 1 scale hscale jet)⁻¹
  let p := profileSlope scale (height 1 scale hscale jet)
  let χ := axialWeight p d
  let t := p * (1 - d)
  have hd : 0 < d := inv_pos.mpr (denominator_pos 1 scale hscale jet)
  have hsl : (w 0) ^ 2 = 1 - d := orthonormal_axial_slope_square scale hscale jet haxis
  have hd1 : d ≤ 1 := by linarith only [hsl, sq_nonneg (w 0)]
  have hp : 0 ≤ p := (profileSlope_bounds hscale.le _).1
  have hχ : 0 ≤ χ := (axialWeight_pos hp hd hd1).le
  have hχ1 : χ ≤ 1 := axialWeight_le_one hp hd1
  have ht : 0 ≤ t := mul_nonneg hp (sub_nonneg.mpr hd1)
  have hsum (A : CovariantTensor) : sumTensor 1 A scale hscale jet = A + H := by
    simp [sumTensor, H]
  have htrace (A : CovariantTensor) : traceValue 1 A scale hscale jet =
      axialCriticalTrace χ (sumTensor 1 A scale hscale jet) :=
    orthonormal_axial_trace A scale hscale jet haxis
  have hF : F = axialCriticalTrace χ K + Fh := by
    change traceValue 1 K scale hscale jet = _ + traceValue 1 0 scale hscale jet
    rw [htrace K, htrace 0, hsum K]
    change axialCriticalTrace χ (K + H) = axialCriticalTrace χ K + axialCriticalTrace χ H
    simp only [axialCriticalTrace, transverseTrace, Matrix.add_apply]
    ring
  have hFh : Fh ^ 2 ≤ 2 * F ^ 2 + 2 * axialCriticalTrace χ K ^ 2 := by
    rw [hF]
    nlinarith only [sq_nonneg (Fh + 2 * axialCriticalTrace χ K)]
  have htraceLoss : t * Fh ^ 2 ≤ t * (2 * F ^ 2 + 6 * tensorNormSq 1 K) := by
    apply mul_le_mul_of_nonneg_left _ ht
    linarith only [hFh, axialCriticalTrace_square_le χ hχ hχ1 K]
  have hE (A : CovariantTensor) : quadratic 1 A scale hscale jet =
      axialCriticalEnergy χ (sumTensor 1 A scale hscale jet) :=
    quadratic_eq_axialCriticalEnergy A scale hscale jet haxis hcritical
  have hneg : 0 ≤ quadratic 1 (-K) scale hscale jet := by
    have hc := orthonormal_axial_quadratic_controls_height (-K) scale hscale jet haxis
      (fun i j => by simp only [Matrix.neg_apply, hK i j]) hH
    dsimp only at hc
    simpa only [hcritical, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using hc
  have hpar := axialCriticalEnergy_parallelogram χ K H
  have hpair : quadratic 1 K scale hscale jet + quadratic 1 (-K) scale hscale jet =
      2 * axialCriticalEnergy χ K + 2 * quadratic 1 0 scale hscale jet := by
    rw [hE K, hE (-K), hE 0, hsum K, hsum (-K)]
    exact hpar
  have hb := orthonormal_critical_bochner_lower 0 scale hscale jet haxis
    (sumTensor_symmetric 1 0 scale hscale jet (by intros; rfl) hH) hcritical
  change quadratic 1 0 scale hscale jet / 2 - t * Fh ^ 2 / 24 ≤ criticalBochnerTensor H w Fh at hb
  change quadratic 1 K scale hscale jet / 4 - (1 + t / 4) * tensorNormSq 1 K -
    t * F ^ 2 / 12 ≤ criticalBochnerTensor H w Fh
  nlinarith only [hb, htraceLoss, hpair, hneg, axialCriticalEnergy_le χ hχ hχ1 K]

end JSPPenrose.FixedProfileJet
