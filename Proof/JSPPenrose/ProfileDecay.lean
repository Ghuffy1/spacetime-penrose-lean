import JSPPenrose.ProfileControl

/-! Uniform differentiated power decay to arbitrary prescribed finite order. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative


variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {f : E → Y} {P : ℝ → E → Y} {d : ℕ}

theorem EndProfile.bound (h : EndProfile d f P) {k : ℕ} (hk : ProfileBound P k) :
    ∃ C > (0:ℝ), ∃ r > (0:ℝ), ∀ x : E, r < ‖x‖ →
      ‖f x‖ ≤ C * ‖x‖ ^ (-((d:ℝ) + k)) := by
  obtain ⟨u,hu,hs⟩ := h.scaled
  obtain ⟨C,hC,hb⟩ := hk
  obtain ⟨v,hv⟩ := eventually_atTop.mp (tendsto_inv_atTop_zero.eventually hb)
  refine ⟨C,hC,max u v,hu.trans_le (le_max_left _ _),?_⟩
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := max_lt_iff.mp hx
  have hp := hu.trans hx₁
  have ht := inv_pos.mpr hp
  have hn : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg ht.le,inv_mul_cancel₀ hp.ne']
  have hm : u * ‖x‖⁻¹ < ‖‖x‖⁻¹ • x‖ := by
    rw [hn,← div_eq_mul_inv,div_lt_one hp]
    exact hx₁
  have he := hs _ ht _ hm
  rw [inv_inv,smul_inv_smul₀ hp.ne'] at he
  have hr := hv ‖x‖ hx₂.le _ hn
  rw [Real.norm_of_nonneg ht.le] at hr
  calc
    ‖f x‖ = (‖x‖⁻¹)^d * ‖P ‖x‖⁻¹ (‖x‖⁻¹ • x)‖ := by
      rw [he,norm_smul,Real.norm_of_nonneg (pow_pos ht d).le]
    _ ≤ (‖x‖⁻¹)^d * (C * (‖x‖⁻¹)^k) := mul_le_mul_of_nonneg_left hr (pow_pos ht d).le
    _ = _ := by
      rw [Real.rpow_neg hp.le,Real.rpow_add hp,Real.rpow_natCast,Real.rpow_natCast,
        mul_inv,inv_pow,inv_pow]
      ring

theorem decay_succ {a : ℝ} {n : ℕ}
    (h : ∃ C > (0:ℝ), ∃ r > (0:ℝ), ∀ x : E, r < ‖x‖ → ‖f x‖ ≤ C * ‖x‖ ^ (-a))
    (hd : DerivativeDecay n (a+1) (fderiv ℝ f)) :
    DerivativeDecay (n+1) a f := by
  obtain ⟨C,hC,r,hr,hf⟩ := h
  obtain ⟨D,hD,s,_,hg⟩ := hd
  refine ⟨max C D,hC.trans_le (le_max_left _ _),max r s,hr.trans_le (le_max_left _ _),?_⟩
  intro k hk x hx
  obtain ⟨hx₁,hx₂⟩ := max_lt_iff.mp hx
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero]
    exact (hf x hx₁).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv,Nat.cast_succ,show a + ((k:ℝ)+1) = a+1+k by ring]
    exact (hg k (Nat.le_of_succ_le_succ hk) x hx₂).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem decay_zero_order {a : ℝ}
    (h : ∃ C > (0:ℝ), ∃ r > (0:ℝ), ∀ x : E, r < ‖x‖ → ‖f x‖ ≤ C * ‖x‖ ^ (-a)) :
    DerivativeDecay 0 a f := by
  obtain ⟨C,hC,r,hr,hf⟩ := h
  refine ⟨C,hC,r,hr,?_⟩
  intro k hk x hx
  obtain rfl := Nat.eq_zero_of_le_zero hk
  simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero] using hf x hx

theorem EndProfile.decay (h : EndProfile d f P) (n : ℕ) :
    DerivativeDecay n d f := by
  induction n generalizing Y d with
  | zero => exact decay_zero_order (by simpa using h.bound h.smooth.bounded)
  | succ n ih =>
    apply decay_succ (by simpa using h.bound h.smooth.bounded)
    simpa only [Nat.cast_succ] using ih h.derivative

theorem EndProfile.improved (h : EndProfile d f P) (hz : ∀ x : E, x ≠ 0 → P 0 x = 0)
    (n : ℕ) : DerivativeDecay n ((d:ℝ) + 1) f := by
  induction n generalizing Y d with
  | zero => exact decay_zero_order (by simpa using h.bound (h.smooth.gain hz))
  | succ n ih =>
    apply decay_succ (by simpa using h.bound (h.smooth.gain hz))
    simpa only [Nat.cast_succ] using ih h.derivative (zeroth_derivative hz)

end JSPPenrose.RestCorrection
