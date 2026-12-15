import JSPPenrose.WeakGradientEnergyStep

/-! Select the freezing tolerance without requiring the solution gradient
to have a prescribed Hölder exponent. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

theorem energy_scale (C ell : ℝ) (hc : 0 ≤ C) (hl : 0 < ell) :
    ∃ s ∈ Ioo (0:ℝ) 1, 2048*s ≤ 1/4 ∧ ∃ δ > (0:ℝ), ∃ H ≥ (0:ℝ),
    ∀ E G : ℝ, 0 ≤ E →
      4 * (C * (2048*s)^3) * E +
        (4 * (C * (2048*s)^3) + 2) * (2 * ell⁻¹ ^ 2 * (δ ^ 2 * E + G)) ≤
        s^(5/2:ℝ)/2 * E + H * G := by
  let D := 4*C*(2048:ℝ)^3
  have cont : Continuous (fun t => D * Real.sqrt t) := continuous_const.mul Real.continuous_sqrt
  have small : ∀ᶠ t : ℝ in 𝓝 0, D * Real.sqrt t < 1/4 :=
    cont.continuousAt.eventually (gt_mem_nhds (by norm_num : D * Real.sqrt 0 < 1/4))
  have tiny : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0:ℝ) (1/8192) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨s,⟨hs,hs'⟩,hds⟩ := (tiny.and (small.filter_mono nhdsWithin_le_nhds)).exists
  let A := 4 * (C * (2048*s)^3)
  let H := (A+2) * (2 * ell⁻¹ ^ 2)
  have hH : 0 < H := by dsimp only [H,A]; positivity
  let δ := Real.sqrt (s^(5/2:ℝ)/(4*H))
  have hd : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hmass : H * δ^2 = s^(5/2:ℝ)/4 := by
    dsimp only [δ]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have exp : Real.sqrt s * s^(5/2:ℝ) = s^3 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hs]
    norm_num
  have absorb : A ≤ s^(5/2:ℝ)/4 := by
    calc
      _ = D * (Real.sqrt s * s^(5/2:ℝ)) := by rw [exp]; dsimp only [D,A]; ring
      _ = D * Real.sqrt s * s^(5/2:ℝ) := (mul_assoc _ _ _).symm
      _ ≤ 1/4 * s^(5/2:ℝ) := mul_le_mul_of_nonneg_right hds.le (by positivity)
      _ = _ := by ring
  refine ⟨s,⟨hs,by linarith only [hs']⟩,by linarith only [hs'],δ,hd,H,hH.le,?_⟩
  intro E G he
  change A * E + (A+2)*(2 * ell⁻¹ ^ 2 * (δ^2 * E + G)) ≤ _
  rw [← mul_assoc (A+2) (2 * ell⁻¹ ^ 2)]
  change A * E + H * (δ^2 * E + G) ≤ _
  rw [mul_add H,← mul_assoc H,hmass]
  linarith only [mul_le_mul_of_nonneg_right absorb he]

end JSPPenrose.CompactFlatHessian
