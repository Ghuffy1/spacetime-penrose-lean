module
public import JSPPenrose.CompactQuadraticAbsorption

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
namespace JSPPenrose.LocalLpFreezing
open MeasureTheory Filter Set EllipticPdes.Regularity EllipticPdes.Sobolev
open scoped NNReal ENNReal ContDiff

/-- A smooth compactly supported profile of sufficiently small amplitude has a uniform
fourth-power Hessian bound for the variable-coefficient quadratic-growth equation.
The source budget and cutoff cost are shared data. Neither derivative norm is assumed. -/
theorem exists_small_amplitude_hessian_bound (ell K B D : ℝ) (hell : 0 < ell)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ δ > (0:ℝ), ∃ m > (0:ℝ), ∃ T ≥ (0:ℝ),
    ∀ (A₀ : Mat) (A : E → Mat) (s : Set E) (φ η b : E → ℝ),
      (∀ ξ : E, ell * ‖ξ‖^2 ≤ A₀.toQuadraticForm' ξ) →
      IsClosed s → ContDiff ℝ (⊤:ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ s →
      (∀ᵐ x ∂volume, x ∈ s → ∀ i j, |A x i j-A₀ i j| ≤ δ*ell) →
      ContDiff ℝ 1 η → HasCompactSupport η → (∀ x ∈ tsupport φ, η x = 1) →
      (∀ j : Fin 3, (∫ x, partialD j η x ^ 8) ≤ D) → (∀ x ∈ tsupport η, |φ x| ≤ m) →
      MemLp (classicalPrincipal A φ) 4 volume → Integrable (fun x => (b x)^4) →
      (∫ x, (b x)^4) ≤ B → (∀ᵐ x ∂volume, 0 ≤ b x) →
      (∀ᵐ x ∂volume, |classicalPrincipal A φ x| ≤ b x + K * ∑ j : Fin 3, (partialD j φ x)^2) →
      (∫ x, ‖iteratedFDeriv ℝ 2 φ x‖^(4:ℕ)) ≤ T := by
  obtain ⟨C,δ,hδ,hfreeze⟩ := smooth_fourth_energy
  let q := 64*((C:ℝ)/ell)^4
  let hessFactor : ℝ := 14*28^3
  let N := q*K^4*3*hessFactor
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hp : 0 ≤ hessFactor := by norm_num [hessFactor]
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  let m := min 1 (1/(2*(N+1)))
  have hm : 0 < m := lt_min one_pos (by positivity)
  have hpow : m^(4:ℕ) ≤ m := by
    calc m^4 ≤ m^1 := pow_le_pow_of_le_one hm.le (min_le_left _ _) (by decide)
         _ = m := pow_one _
  have hsmall : N*m^4 ≤ 1/2 := by
    have hmin : m*(2*(N+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith only [hmin,hm.le,mul_le_mul_of_nonneg_left hpow hN]
  let cut := (16*32^7)*m^8*D
  have hcut : 0 ≤ cut := by dsimp only [cut]; positivity
  refine ⟨δ,hδ,m,hm,2*q*(B+K^4*3*cut),by positivity,?_⟩
  intro A₀ A s φ η b hco hs hφ hc hsub ha hη hcη hone hDη hφm hf hbi hbudget hb hsrc
  let H := ∫ x, ‖iteratedFDeriv ℝ 2 φ x‖^(4:ℕ)
  let g (j : Fin 3) (x : E) := partialD j φ x ^ 8
  let G (j : Fin 3) := ∫ x, g j x
  have hpint (j : Fin 3) : Integrable (g j) :=
    integrable_compact_power _ (contDiff_partialD hφ j).continuous
      (hasCompactSupport_partialD hc j) 8 (by norm_num)
  have hg (j : Fin 3) : G j ≤ cut+hessFactor*m^4*H := by
    apply (eighth_of_fourth φ η hφ hc hη hcη hone m hφm j).trans
    exact add_le_add (mul_le_mul_of_nonneg_left (hDη j) (by positivity)) le_rfl
  have hfi : Integrable (fun x => (classicalPrincipal A φ x)^4) := by
    simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using hf.integrable_norm_pow
        (p:=4) (by norm_num)
  have hsum := (hpint 0).add (hpint 1)
  have hint := hsum.add (hpint 2)
  have hintR := hbi.add (hint.const_mul (K^4))
  have hi := integral_mono_ae hfi (hintR.const_mul 64) (by
    filter_upwards [hb,hsrc] with x hx hsource
    change (classicalPrincipal A φ x)^4 ≤ 64*((b x)^4+K^4*(g 0 x+g 1 x+g 2 x))
    apply fourth_of_quadratic_source hx hK
    simpa only [Fin.sum_univ_three] using hsource)
  have h1 := integral_add (hpint 0) (hpint 1)
  have h2 := integral_add hsum (hpint 2)
  rw [integral_const_mul] at hi
  simp only [Pi.add_apply] at hi h1 h2
  have hadd := integral_add hbi (hint.const_mul (K^4))
  simp only [Pi.add_apply] at hadd
  rw [hadd,integral_const_mul,h2,h1] at hi
  have hF := hfreeze A₀ ell hell hco A s φ hs hφ hc hsub ha hf
  have hQ : H ≤ q*(B+K^4*(G 0+G 1+G 2)) := by
    apply hF.trans
    calc
      _ ≤ ((C:ℝ)/ell)^4 * (64*((∫ x, b x^4)+K^4*(G 0+G 1+G 2))) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
      _ ≤ ((C:ℝ)/ell)^4 * (64*(B+K^4*(G 0+G 1+G 2))) := by gcongr
      _ = _ := by dsimp [q]; ring
  have hH : 0 ≤ H := integral_nonneg (fun _ => by positivity)
  have hTotal := add_le_add (add_le_add (hg 0) (hg 1)) (hg 2)
  have hStep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTotal
    (pow_nonneg hK 4)) hq
  have hAbs := mul_le_mul_of_nonneg_right hsmall hH
  dsimp only [N] at hAbs
  change H ≤ _
  linarith only [hQ,hStep,hAbs]

end JSPPenrose.LocalLpFreezing
