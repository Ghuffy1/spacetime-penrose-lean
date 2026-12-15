module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Tactic

/-! Passing the measured first Hessian budget to the actual fourth-power forcing
of the second equation. The conclusion holds on every smaller measure. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedProfileJet
open MeasureTheory Filter
open scoped ENNReal
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ ν : Measure X}

theorem second_square_L4_of_L8 {f : X → E} (hμ : ν ≤ μ) (hf : MemLp f 8 μ)
    {B : ℝ} (hB : lpNorm f 8 μ ≤ B) :
    MemLp (fun x => ‖f x‖^2) 4 ν ∧ lpNorm (fun x => ‖f x‖^2) 4 ν ≤ B^2 := by
  have hn := hf.mono_measure hμ
  have he : eLpNorm (fun x => ‖f x‖^2) 4 ν = eLpNorm f 8 ν ^ (2:ℕ) := by
    have hh := eLpNorm_norm_rpow (p:=4) f hn.aestronglyMeasurable (by norm_num : (0:ℝ)<2)
    norm_num only [Real.rpow_ofNat,ENNReal.rpow_ofNat,ENNReal.ofReal_ofNat,show (4:ℝ≥0∞)*2=8 by norm_num] at hh
    exact hh
  have ht : MemLp (fun x => ‖f x‖^2) 4 ν := by
    change eLpNorm _ _ _ < ⊤
    rw [he,pow_two]
    exact ENNReal.mul_lt_top hn.eLpNorm_lt_top hn.eLpNorm_lt_top
  refine ⟨ht,?_⟩
  have hle : lpNorm f 8 ν ≤ B := (ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hμ)).trans hB
  rw [←toReal_eLpNorm,he,ENNReal.toReal_pow,toReal_eLpNorm]
  exact pow_le_pow_left₀ lpNorm_nonneg hle 2

private theorem integral_norm_eight (f : X → E) (hf : AEStronglyMeasurable f ν) :
    (∫ x, ‖f x‖^(8:ℕ) ∂ν) = lpNorm f 8 ν ^ (8:ℕ) := by
  symm
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf]
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_natCast,Real.rpow_ofNat]
  rw [←Real.rpow_mul_natCast (integral_nonneg (fun _ => by positivity))]
  norm_num

/-- A compactly supported cutoff may use the whole background Hessian budget
on any smaller patch, with its actual volume in the additive term. -/
theorem second_forcing_fourth_budget [IsFiniteMeasure ν] {f : X → E} (C : ℝ)
    (hμ : ν ≤ μ) (hf : MemLp f 8 μ) {B : ℝ} (hB : lpNorm f 8 μ ≤ B) :
    Integrable (fun x => (C*(1+‖f x‖^2))^4) ν ∧
      (∫ x, (C*(1+‖f x‖^2))^4 ∂ν) ≤ 8*C^4*(ν.real Set.univ+B^8) := by
  have hn := hf.mono_measure hμ
  have hh : Integrable (fun x => ‖f x‖^8) ν := hn.integrable_norm_pow (by norm_num)
  let g := fun x => (8*C^4)*(1+‖f x‖^8)
  have hg : Integrable g ν := ((integrable_const (1:ℝ)).add hh).const_mul _
  have hle (x) : (C*(1+‖f x‖^2))^4 ≤ g x := by
    let n := ‖f x‖^2
    have hi : (1+n)^4 ≤ 8*(1+n^4) := by
      have hpos : 0 ≤ 7*n^2+10*n+7 := by dsimp [n]; positivity
      nlinarith only [mul_nonneg (sq_nonneg (n-1)) hpos]
    have hk := mul_le_mul_of_nonneg_left hi (show 0 ≤ C^4 by positivity)
    dsimp only [g,n] at *
    rw [mul_pow]
    linarith only [hk]
  have hmeas : AEStronglyMeasurable (fun x => (C*(1+‖f x‖^2))^4) ν :=
    (aestronglyMeasurable_const.mul (aestronglyMeasurable_const.add (hn.aestronglyMeasurable.norm.pow 2))).pow 4
  have hi : Integrable (fun x => (C*(1+‖f x‖^2))^4) ν := hg.mono' hmeas (ae_of_all _ fun x => by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(C*(1+‖f x‖^2))^4)] using hle x)
  refine ⟨hi,(integral_mono hi hg hle).trans ?_⟩
  have hle' : lpNorm f 8 ν ≤ B := (ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hμ)).trans hB
  change (∫ x, (8*C^4)*(1+‖f x‖^8) ∂ν) ≤ _
  rw [integral_const_mul,integral_add (integrable_const (1:ℝ)) hh,integral_const,integral_norm_eight f hn.aestronglyMeasurable]
  simp only [smul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (pow_le_pow_left₀ lpNorm_nonneg hle' 8)) (by positivity)

end JSPPenrose.FixedProfileJet
