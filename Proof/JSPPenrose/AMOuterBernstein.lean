import JSPPenrose.AMOuterTableEnergy

/-! The maximum of the localized derivative quotient controls both leading energies. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

variable {ι : Type*} [Fintype ι] {v : ι → Field} {p : SpatialPoint}
    {S : Scale} {x : ℕ → SpatialPoint} {V : ℕ → ι → Field} {A : ℕ → V₂}
    {q k d e : ℕ} {F : Seq} {c : ℝ}

def ratio (χ : Field) (M : ℝ) (v : ι → Field) : Field :=
  fun p => χ p^2 * energy (der v) p / (M - energy v p)

def error0 (A : V₂) (M : ℝ) (v : ι → Field) (p : SpatialPoint) : ℝ :=
  (M - energy v p) * source A (der v) p + energy (der v) p * source A v p

def error1 (A : V₂) (χ : Field) (M : ℝ) (v : ι → Field) (p : SpatialPoint) : ℝ :=
  (M - energy v p) * (bil A (grad χ p) (grad (energy (der v)) p) +
    bil A (grad (energy (der v)) p) (grad χ p))

def error2 (A : V₂) (χ : Field) (M : ℝ) (v : ι → Field) (p : SpatialPoint) : ℝ :=
  (M - energy v p) * energy (der v) p *
    (χ p * op A χ p + bil A (grad χ p) (grad χ p))

theorem ratio_max {χ : Field} {M : ℝ} (hm : IsLocalMax (ratio χ M v) p)
    (h : ∀ᶠ y in 𝓝 p, 0 < M - energy v y) :
    IsLocalMax (fun y => χ y^2 * energy (der v) y + ratio χ M v p * energy v y) p := by
  have he : χ p ^ 2 * energy (der v) p = ratio χ M v p * (M - energy v p) :=
    (div_mul_cancel₀ _ h.self_of_nhds.ne').symm
  filter_upwards [hm,h] with y hy hd
  have hx := (div_le_iff₀ hd).mp hy
  linarith only [hx,he]

theorem cutoff_op (A : V₂) {χ f : Field} (hχ : Germ χ p) (hf : Germ f p) :
    op A (fun z => χ z ^ 2 * f z) p =
      χ p^2 * op A f p + 2 * f p * (χ p * op A χ p + bil A (grad χ p) (grad χ p)) +
      2 * χ p * (bil A (grad χ p) (grad f p) + bil A (grad f p) (grad χ p)) := by
  have hg : grad (fun z => χ z * χ z) p = (2 * χ p) • grad χ p := by
    ext i
    simp only [grad,pd_mul hχ hχ,Pi.smul_apply,smul_eq_mul]
    ring
  simp only [sq,op_mul A (hχ.mul hχ) hf,op_mul A hχ hχ,hg,bil_smul_left,bil_smul_right]
  ring

theorem bernstein {A : V₂} {χ : Field} {M : ℝ}
    (hc : 0 < c) (ha : coercive A c)
    (hχ : Germ χ p) (hp : 0 < χ p) (hg : ∀ i, Germ (v i) p)
    (hd : 1 ≤ M - energy v p) (hm : IsLocalMax (ratio χ M v) p) :
    c * (energy (der v) p ^ 2 + energy (der (der v)) p) + error0 A M v p +
      error1 A χ M v p / χ p + error2 A χ M v p / χ p ^ 2 ≤ 0 := by
  have hden : 0 < M - energy v p := zero_lt_one.trans_le hd
  have hh := energy_germ hg
  have he := energy_germ (der_germ hg)
  have ht := ratio_max hm
    ((continuousAt_const.sub hh.smooth.continuousAt).eventually (lt_mem_nhds hden))
  have hχ2 : Germ (fun z => χ z^2) p := by simpa only [sq] using hχ.mul hχ
  have hq := op_nonpos (A:=A)
    ((hχ2.mul he).add ((germ_const p (ratio χ M v p)).mul hh)) ht
      (fun v => (mul_nonneg hc.le (d₁_nonneg _)).trans (ha v))
  rw [op_add A (hχ2.mul he) ((germ_const p (ratio χ M v p)).mul hh),
    cutoff_op A hχ he,op_const_mul A _ hh,energy_op A (der_germ hg),energy_op A hg] at hq
  have hγ := mul_le_mul_of_nonneg_left (gamma_lower ha v p) (energy_nn (der v) p)
  have hδ := (le_mul_of_one_le_left
    (mul_nonneg hc.le (energy_nn (der (der v)) p)) hd).trans
      (mul_le_mul_of_nonneg_left (gamma_lower ha (der v) p) hden.le)
  have hq' := mul_nonpos_of_nonneg_of_nonpos hden.le hq
  unfold ratio at hq'
  have hq'' := (show (M - energy v p) * (χ p ^ 2 * energy (der v) p /
      (M - energy v p)) = χ p ^ 2 * energy (der v) p by field_simp)
  rw [mul_add,← mul_assoc (M - energy v p) (_ / _),hq''] at hq'
  unfold error0 error1 error2
  field_simp
  linarith only [hq',mul_le_mul_of_nonneg_left hγ (sq_nonneg (χ p)),
    mul_le_mul_of_nonneg_left hδ (sq_nonneg (χ p))]

end Higher

end JSPPenrose.AMOuter.Curvature
