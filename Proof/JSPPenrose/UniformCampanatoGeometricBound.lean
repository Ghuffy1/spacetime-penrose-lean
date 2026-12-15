module

public import JSPPenrose.CampanatoIteration
public import JSPPenrose.OscillationIteration

/-!
One common majorant converts coupled mean and excess recurrences into
geometric decay for every member of an arbitrary indexed family. The
rate, constant and spatial exponent are chosen before the family index.
-/

@[expose] public section

namespace JSPPenrose.CampanatoIteration

noncomputable section

theorem exists_uniform_geometric_error_bound
    {I : Type*} (error mean : I → ℕ → ℝ)
    (contraction perturbation meanGrowth sourceBound driftBound initialRadius ratio exponent initialBound : ℝ)
    (herror : ∀ label index, 0 ≤ error label index)
    (hmean : ∀ label index, 0 ≤ mean label index)
    (hcontraction : 0 ≤ contraction) (hcontractionSmall : contraction < 1)
    (hperturbation : 0 ≤ perturbation) (hmeanGrowth : 0 ≤ meanGrowth)
    (hsourceBound : 0 ≤ sourceBound) (hdriftBound : 0 ≤ driftBound)
    (hinitialRadius : 0 ≤ initialRadius) (hratio : 0 < ratio) (hratioSmall : ratio < 1)
    (hexponent : 0 < exponent) (hinitialBound : 0 ≤ initialBound)
    (herrorInitial : ∀ label, error label 0 ≤ initialBound)
    (hmeanInitial : ∀ label, mean label 0 ≤ initialBound)
    (herrorStep : ∀ label index,
      error label (index + 1) ≤ contraction * error label index +
        perturbation * (initialRadius * ratio ^ index) ^ exponent *
          (sourceBound + driftBound * (mean label index + error label index)))
    (hmeanStep : ∀ label index,
      mean label (index + 1) ≤ mean label index + meanGrowth * error label index) :
    ∃ rate > (0 : ℝ), rate < 1 ∧ ∃ holderExponent > (0 : ℝ),
      ratio ^ holderExponent = rate ∧ ∃ bound ≥ (0 : ℝ),
        ∀ label index, error label index ≤ bound * rate ^ index := by
  let coupling := (meanGrowth + 1) / (1 - contraction)
  have hdenominator : 0 < 1 - contraction := sub_pos.mpr hcontractionSmall
  have hcoupling : 1 ≤ coupling := by
    apply (le_div_iff₀ hdenominator).mpr
    linarith
  have hcouplingNonnegative : 0 ≤ coupling := zero_le_one.trans hcoupling
  let uniformBound := ((1 + coupling) * initialBound + sourceBound) *
    Real.exp (coupling * perturbation * (driftBound + 1) *
      (initialRadius ^ exponent / (1 - ratio ^ exponent)))
  have huniformNonnegative : 0 ≤ uniformBound := by
    apply mul_nonneg _ (Real.exp_nonneg _)
    exact add_nonneg (mul_nonneg (by linarith) hinitialBound) hsourceBound
  have hcoupled (label : I) (index : ℕ) :
      mean label index + coupling * error label index ≤ uniformBound := by
    have h := coupled_geometric_sequences_bound (herror label) (hmean label)
      hcontraction hcontractionSmall hperturbation hmeanGrowth hsourceBound hdriftBound
      hinitialRadius hratio.le hratioSmall hexponent (herrorStep label) (hmeanStep label) index
    change mean label index + coupling * error label index ≤
      (mean label 0 + coupling * error label 0 + sourceBound) *
        Real.exp (coupling * perturbation * (driftBound + 1) *
          (initialRadius ^ exponent / (1 - ratio ^ exponent))) at h
    have hinitial : mean label 0 + coupling * error label 0 + sourceBound ≤
        (1 + coupling) * initialBound + sourceBound := by
      nlinarith [hmeanInitial label,
        mul_le_mul_of_nonneg_left (herrorInitial label) hcouplingNonnegative]
    exact h.trans (mul_le_mul_of_nonneg_right hinitial (Real.exp_nonneg _))
  have hsum (label : I) (index : ℕ) :
      mean label index + error label index ≤ uniformBound := by
    have h := hcoupled label index
    nlinarith [mul_nonneg (sub_nonneg.mpr hcoupling) (herror label index)]
  let spatialRate := ratio ^ exponent
  have hspatial : 0 ≤ spatialRate := Real.rpow_nonneg hratio.le exponent
  have hspatialSmall : spatialRate < 1 := Real.rpow_lt_one hratio.le hratioSmall hexponent
  let forcingBound := perturbation * initialRadius ^ exponent * (sourceBound + driftBound * uniformBound)
  have hforcing : 0 ≤ forcingBound :=
    mul_nonneg (mul_nonneg hperturbation (Real.rpow_nonneg hinitialRadius exponent))
      (add_nonneg hsourceBound (mul_nonneg hdriftBound huniformNonnegative))
  have hpower (index : ℕ) : (initialRadius * ratio ^ index) ^ exponent =
      initialRadius ^ exponent * spatialRate ^ index := by
    rw [Real.mul_rpow hinitialRadius (pow_nonneg hratio.le index),
      ← Real.rpow_natCast_mul hratio.le index exponent,
      mul_comm (index : ℝ) exponent, Real.rpow_mul_natCast hratio.le exponent index]
  have hlinear (label : I) (index : ℕ) :
      error label (index + 1) ≤ contraction * error label index + forcingBound * spatialRate ^ index := by
    have hweight : 0 ≤ perturbation * (initialRadius * ratio ^ index) ^ exponent :=
      mul_nonneg hperturbation (Real.rpow_nonneg (mul_nonneg hinitialRadius (pow_nonneg hratio.le index)) exponent)
    calc
      _ ≤ contraction * error label index + perturbation * (initialRadius * ratio ^ index) ^ exponent *
          (sourceBound + driftBound * (mean label index + error label index)) := herrorStep label index
      _ ≤ contraction * error label index + perturbation * (initialRadius * ratio ^ index) ^ exponent *
          (sourceBound + driftBound * uniformBound) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hsum label index) hdriftBound)) hweight)
      _ = _ := by rw [hpower]; dsimp only [forcingBound]; ring
  let majorant : ℕ → ℝ := Nat.rec initialBound
    (fun index previous => contraction * previous + forcingBound * spatialRate ^ index)
  have hmajorantZero : majorant 0 = initialBound := rfl
  have hmajorantStep (index : ℕ) : majorant (index + 1) =
      contraction * majorant index + forcingBound * spatialRate ^ index := rfl
  have hdominated (label : I) (index : ℕ) : error label index ≤ majorant index := by
    induction index with
    | zero => simpa only [hmajorantZero] using herrorInitial label
    | succ index hinduction =>
      rw [hmajorantStep]
      exact (hlinear label index).trans
        (add_le_add (mul_le_mul_of_nonneg_left hinduction hcontraction) le_rfl)
  obtain ⟨rate, hrate, hrateSmall, bound, hbound, hmajorant⟩ :=
    DeGiorgi.inhomogeneous_oscillation_iteration (oscillation := majorant) hcontraction hcontractionSmall
      hspatial hspatialSmall hforcing (fun index => (hmajorantStep index).le)
  obtain ⟨holderExponent, hholderExponent, hrateExponent⟩ :=
    DeGiorgi.exists_geometric_holder_exponent hratio hratioSmall hrate hrateSmall
  exact ⟨rate, hrate, hrateSmall, holderExponent, hholderExponent, hrateExponent,
    bound, hbound, fun label index => (hdominated label index).trans (hmajorant index)⟩

end

end JSPPenrose.CampanatoIteration
