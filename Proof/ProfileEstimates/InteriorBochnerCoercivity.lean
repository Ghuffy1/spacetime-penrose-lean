module

public import ProfileEstimates.CriticalBochner

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Matrix CoupledWarp ClosedFloorEstimates
open scoped BigOperators

/-- The critical tensor quadratic minus half the profile energy, with the
trace loss restored, is an exact sum of nonnegative terms. -/
theorem axial_bochner_remainder (transverse mixed d χ responseTerm q F : ℝ)
    (hresponse : χ * (4 + responseTerm) = 4 * d) :
    transverse + (1 + d) * mixed + χ * (1 + d - χ / 2) * q ^ 2 - d * F * q + F ^ 2 / 2 =
      floorQuadratic χ transverse mixed q F / 2 - responseTerm * F ^ 2 / 24 +
        (3 * transverse / 4 + (1 / 2 + d) * mixed + χ * (1 - d) * q ^ 2 / 2 +
          (3 + responseTerm) * (F - 3 * χ * q) ^ 2 / 24) := by
  have hd : d = χ * (4 + responseTerm) / 4 := by linarith only [hresponse]
  rw [hd]
  unfold floorQuadratic
  ring

/-- Pointwise Bochner lower bound for the complete profile tensor at a
critical height in a slope-aligned orthonormal frame. -/
theorem orthonormal_critical_bochner_lower
    (tensor : CovariantTensor) (scale : ℝ) (hscale : 0 < scale) (jet : Input)
    (haxis : ∀ index ≠ (0 : SpatialIndex), jet.2.2.1 index = 0)
    (hsymmetric : ∀ i j, sumTensor 1 tensor scale hscale jet i j =
      sumTensor 1 tensor scale hscale jet j i)
    (hcritical : heightCovector 1 scale hscale jet = 0) :
    let S := sumTensor 1 tensor scale hscale jet
    let w := slopeVector 1 scale hscale jet
    let F := traceValue 1 tensor scale hscale jet
    let d := (denominator 1 scale hscale jet)⁻¹
    let p := profileSlope scale (height 1 scale hscale jet)
    quadratic 1 tensor scale hscale jet / 2 - p * (1 - d) * F ^ 2 / 24 ≤
      criticalBochnerTensor S w F := by
  let S := sumTensor 1 tensor scale hscale jet
  let w := slopeVector 1 scale hscale jet
  let F := traceValue 1 tensor scale hscale jet
  let d := (denominator 1 scale hscale jet)⁻¹
  let p := profileSlope scale (height 1 scale hscale jet)
  let χ := axialWeight p d
  let q := S 0 0
  let M := (S 0 1) ^ 2 + (S 0 2) ^ 2
  let U := transverseTraceFreeSquare S
  let t := p * (1 - d)
  have hsl : (w 0) ^ 2 = 1 - d := orthonormal_axial_slope_square scale hscale jet haxis
  have hd : 0 < d := inv_pos.mpr (denominator_pos 1 scale hscale jet)
  have hd1 : d ≤ 1 := by linarith only [hsl, sq_nonneg (w 0)]
  have hp : 0 ≤ p := (profileSlope_bounds hscale.le _).1
  have ht : 0 ≤ t := mul_nonneg hp (sub_nonneg.mpr hd1)
  have hχ : 0 < χ := axialWeight_pos hp hd hd1
  have hresp : χ * (4 + t) = 4 * d := by
    change (4 * d / (4 + t)) * (4 + t) = _
    exact div_mul_cancel₀ _ (by positivity)
  have htr : F = transverseTrace S + χ * q := orthonormal_axial_trace tensor scale hscale jet haxis
  have hUtr : transverseTrace S = F - χ * q := by linarith only [htr]
  have hm : tensorTrace 1 S = F - χ * q + q := by rw [tensorTrace_one_axial, hUtr]
  have hn : tensorNormSq 1 S = U + (F - χ * q) ^ 2 / 2 + 2 * M + q ^ 2 := by
    rw [tensorNormSq_one_axial S hsymmetric, hUtr]
  have he : quadratic 1 tensor scale hscale jet = floorQuadratic χ U M q F := by
    rw [quadratic_at_critical_height 1 tensor scale hscale jet hcritical]
    change (tensorNormSq 1 S - tensorTrace 1 S ^ 2) / 2 + F * tensorTrace 1 S = _
    rw [hm, hn]
    unfold floorQuadratic
    ring
  have hw : w = ![w 0, 0, 0] := orthonormal_axial_slopeVector scale hscale jet haxis
  have ha (i : SpatialIndex) : (S *ᵥ w) i = S i 0 * w 0 := by
    conv_lhs => rw [hw]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have haa : (S *ᵥ w) ⬝ᵥ (S *ᵥ w) = (1 - d) * (q ^ 2 + M) := by
    have hS : ∀ i j, S i j = S j i := hsymmetric
    simp only [dotProduct, Fin.sum_univ_three, ha, hS 1 0, hS 2 0]
    rw [← hsl]
    change _ = (w 0) ^ 2 * ((S 0 0) ^ 2 + ((S 0 1) ^ 2 + (S 0 2) ^ 2))
    ring
  have hpair : tensorPairing S w w = (1 - d) * q := by
    conv_lhs => rw [hw]
    rw [← hsl]
    simp [tensorPairing, Fin.sum_univ_three, q]
    ring
  have hQ : criticalBochnerTensor S w F =
      U + (1 + d) * M + χ * (1 + d - χ / 2) * q ^ 2 - d * F * q + F ^ 2 / 2 := by
    unfold criticalBochnerTensor
    rw [hn, hm, haa, hpair]
    ring
  have hU : 0 ≤ U := by unfold U transverseTraceFreeSquare; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hdiff := sub_nonneg.mpr hd1
  have hrest : 0 ≤ 3 * U / 4 + (1 / 2 + d) * M + χ * (1 - d) * q ^ 2 / 2 +
      (3 + t) * (F - 3 * χ * q) ^ 2 / 24 := by positivity
  change quadratic 1 tensor scale hscale jet / 2 - t * F ^ 2 / 24 ≤ criticalBochnerTensor S w F
  rw [he, hQ, axial_bochner_remainder U M d χ t q F hresp]
  exact le_add_of_nonneg_right hrest

end JSPPenrose.FixedProfileJet
