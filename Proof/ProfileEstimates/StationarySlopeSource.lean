module

public import ProfileEstimates.JoinFirstEquation

@[expose] public section

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Matrix CoupledWarp

/-- At a height contact with zero first-profile slope, the canonical energy
retains the full weighted Hessian and the prepared tensor. -/
theorem quadratic_at_stationary_slope (scale : ℝ) (hs : 0 < scale) (j : Input)
    (K : CovariantTensor) (hdf : j.2.2.1 = 0) (hcritical : heightCovector 1 scale hs j = 0) :
    let S := sumTensor 1 K scale hs j
    quadratic 1 K scale hs j = (tensorNormSq 1 S + (tensorTrace 1 S)^2) / 2 := by
  intro S
  have hv : gradient 1 j = 0 := by simp [gradient,hdf]
  have hw : slopeVector 1 scale hs j = 0 := by simp [slopeVector,hv]
  have hT : traceValue 1 K scale hs j = tensorTrace 1 S := by
    simp [traceValue,hv,tensorPairing,S]
  have hD : differenceTensor 1 K scale hs j = S := by
    simp [differenceTensor,hdf,S]
  simp only [quadratic,hD,hT,hcritical,hw,hdf,smul_zero,Matrix.mulVec_zero,
    dotProduct_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,mul_zero,
    tensorPairing,Pi.zero_apply,Finset.sum_const_zero,add_zero]
  ring

private theorem trace_sq_le_three_norm (A : CovariantTensor) :
    (tensorTrace 1 A)^2 ≤ 3 * tensorNormSq 1 A := by
  rw [tensorTrace_one,tensorNormSq_one]
  simp only [Fin.sum_univ_three]
  nlinarith only [sq_nonneg (A 0 0-A 1 1),sq_nonneg (A 1 1-A 2 2),sq_nonneg (A 2 2-A 0 0),
    sq_nonneg (A 0 1),sq_nonneg (A 0 2),sq_nonneg (A 1 0),sq_nonneg (A 1 2),sq_nonneg (A 2 0),sq_nonneg (A 2 1)]

private theorem norm_add_le_two (A B : CovariantTensor) :
    tensorNormSq 1 (A+B) ≤ 2*(tensorNormSq 1 A + tensorNormSq 1 B) := by
  simp only [tensorNormSq_one,Matrix.add_apply,mul_add,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by nlinarith only [sq_nonneg (A i k-B i k)]

/-- The penalty margin contains only fixed background data. The Hessian of
the first field is arbitrary, as is the sign of its contraction with K. -/
theorem stationary_slope_load_lt_hessian_and_drift (scale : ℝ) (hs : 0 < scale)
    (j : Input) (K : CovariantTensor) (hdf : j.2.2.1 = 0) (hcritical : heightCovector 1 scale hs j = 0)
    (s δ τ ε size ρ P₀ P₁ : ℝ) (hs₀ : 0 ≤ s) (hs₄ : s < 4) (hδ : δ ≤ 1/8)
    (penalty : ℝ → ℝ) (hpen : penalty 0 = 1) (ht : height 1 scale hs j = -ε)
    (hmargin : ρ + tensorNormSq 1 K < size*P₀) :
    let H := fluxWeight 1 scale hs j • j.2.2.2
    scalarLoad 1 K scale hs s δ τ ε size ρ P₀ P₁ penalty j <
      conformalWeight 1 scale hs j * (tensorNormSq 1 H +
        max (1-s) 0 * ∑ i, ∑ k, K i k * H i k) := by
  intro H
  let η := min 1 (4-s)
  let γ := max (1-s) 0
  let N := tensorNormSq 1
  have hη : 0 < η := lt_min one_pos (sub_pos.mpr hs₄)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hγ : 0 ≤ γ := le_max_right _ _
  have hγ₁ : γ ≤ 1 := max_le (by linarith) zero_le_one
  have hγη : γ ≤ η := le_min hγ₁ (max_le (by linarith) (sub_pos.mpr hs₄).le)
  have hγ₂ : γ^2 ≤ η := by nlinarith only [mul_nonneg hγ (sub_nonneg.mpr hγ₁),hγη]
  have hN (A : CovariantTensor) : 0 ≤ N A := by
    change 0 ≤ tensorNormSq 1 A
    rw [tensorNormSq_one]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hcross : 0 ≤ N H + 2 * γ * (∑ i, ∑ k, K i k * H i k) + γ^2 * N K := by
    unfold N
    simp only [tensorNormSq_one,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => by nlinarith only [sq_nonneg (H i k + γ*K i k)]
  have hQ := quadratic_at_stationary_slope scale hs j K hdf hcritical
  change quadratic 1 K scale hs j = (N (K+H) + (tensorTrace 1 (K+H))^2)/2 at hQ
  have hQpos : 0 ≤ quadratic 1 K scale hs j := by rw [hQ]; positivity [hN (K+H)]
  have hQmax : quadratic 1 K scale hs j ≤ 4*(N K+N H) := by
    linarith only [hQ,trace_sq_le_three_norm (K+H),norm_add_le_two K H]
  have hδQ : δ * quadratic 1 K scale hs j ≤ (N K+N H)/2 := by
    linarith only [mul_le_mul_of_nonneg_right hδ hQpos,hQmax]
  have hq : slopeNormSq 1 j = 0 := by simp [slopeNormSq,hdf]
  have hD : denominator 1 scale hs j = 1 := by simp [denominator,hq]
  have hu : 0 < conformalWeight 1 scale hs j := by
    unfold conformalWeight
    rw [hD,Real.sqrt_one,mul_one]
    exact mul_pos (Real.exp_pos _) (profileLapse_pos _ _)
  unfold scalarLoad
  simp only [hq,hD,mul_zero,zero_div,add_zero,inv_one,sub_self,zero_mul,neg_add_cancel,ht,hpen,one_mul]
  rw [mul_comm (min 1 (4-s)) (conformalWeight 1 scale hs j),mul_assoc]
  apply mul_lt_mul_of_pos_left _ hu
  change η * (δ * quadratic 1 K scale hs j + ρ - size*P₀) < N H + γ * _
  have hcharge := mul_lt_mul_of_pos_left hmargin hη
  change η*(ρ+N K) < η*(size*P₀) at hcharge
  nlinarith only [hcross,hcharge,mul_le_mul_of_nonneg_left hδQ hη.le,
    mul_le_mul_of_nonneg_right hγ₂ (hN K),mul_le_mul_of_nonneg_right hη₁ (hN H)]

end JSPPenrose.FixedProfileJet
