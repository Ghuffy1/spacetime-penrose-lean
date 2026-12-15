module

public import ProfileEstimates.GraphCaccioppoli

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open MeasureTheory Filter Set

/-- Cauchy-Schwarz converts the three-dimensional first-order submanifold
inequality for the test |v|^4 into the sixth-power energy inequality.
The geometric first-order inequality is an explicit hypothesis. -/
theorem sixth_power_from_first_order {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (v e : X → ℝ) (S : ℝ) (hS : 0 ≤ S) (hv : AEStronglyMeasurable v μ)
    (h6 : Integrable (fun x => (v x)^6) μ) (he : Integrable e μ)
    (he₀ : ∀ᵐ x ∂μ, 0 ≤ e x)
    (hgeom : (∫ x, (v x)^6 ∂μ) ^ (2 / 3 : ℝ) ≤ S * ∫ x, |v x|^3 * Real.sqrt (e x) ∂μ) :
    (∫ x, (v x)^6 ∂μ) ^ (1 / 3 : ℝ) ≤ S ^ 2 * ∫ x, e x ∂μ := by
  let M := ∫ x, (v x)^6 ∂μ
  let E := ∫ x, e x ∂μ
  have hM : 0 ≤ M := integral_nonneg fun x => by positivity
  have hE : 0 ≤ E := integral_nonneg_of_ae he₀
  have hpower (x : X) : (|v x|^3)^2 = (v x)^6 := by
    calc _ = (|v x|^2)^3 := by ring
         _ = _ := by rw [sq_abs]; ring
  have hv₂ : MemLp (fun x => |v x|^3) 2 μ :=
    (memLp_two_iff_integrable_sq (hv.norm.pow 3 : AEStronglyMeasurable (fun x => |v x|^3) μ)).2
      (by change Integrable (fun x => (|v x|^3)^2) μ; simpa only [hpower] using h6)
  have he₂ : MemLp (fun x => Real.sqrt (e x)) 2 μ :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable he.aestronglyMeasurable)).2
      (he.congr (he₀.mono fun x hx => (Real.sq_sqrt hx).symm))
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (by rw [Real.holderConjugate_iff]; norm_num : (2 : ℝ).HolderConjugate 2)
    (μ := μ) (f := fun x => |v x|^3) (g := fun x => Real.sqrt (e x))
    (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (by simpa using hv₂) (by simpa using he₂)
  simp only [Real.rpow_two, hpower] at hholder
  rw [integral_congr_ae (he₀.mono fun x hx => Real.sq_sqrt hx)] at hholder
  change _ ≤ M ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) at hholder
  have h := hgeom.trans (mul_le_mul_of_nonneg_left hholder hS)
  let a := M ^ (1 / 6 : ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg hM _
  have hpow (n : ℕ) : a ^ n = M ^ ((1/6 : ℝ) * n) := (Real.rpow_mul_natCast hM _ _).symm
  have h4 : a ^ 4 = M ^ (2 / 3 : ℝ) := by rw [hpow]; norm_num
  have h3 : a ^ 3 = M ^ (1 / 2 : ℝ) := by rw [hpow]; norm_num
  have h2 : a ^ 2 = M ^ (1 / 3 : ℝ) := by rw [hpow]; norm_num
  change M ^ (2 / 3 : ℝ) ≤ S * (M ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ)) at h
  rw [← h4, ← h3, ← Real.sqrt_eq_rpow] at h
  change M ^ (1 / 3 : ℝ) ≤ S ^ 2 * E
  rw [← h2]
  rcases eq_or_lt_of_le ha with hz | hpos
  · rw [← hz, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (sq_nonneg S) hE
  · have hb : a ≤ S * Real.sqrt E := by
      apply (mul_le_mul_iff_left₀ (pow_pos hpos 3)).mp
      nlinarith only [h]
    have hh := pow_le_pow_left₀ ha hb 2
    rwa [mul_pow, Real.sq_sqrt hE] at hh

def cutoffPowerDerivative (j : Input) (k η : ℝ) (dη : CartesianPoint) : CartesianPoint :=
  fun i => Real.exp (k * j.1) * (dη i + k * η * j.2.1 i)

theorem cutoff_power_graph_gradient_le (j : Input) (k η : ℝ) (dη : CartesianPoint)
    (ha : ∀ i ≠ (0 : SpatialIndex), j.2.2.1 i = 0) :
    ordinaryGraphGradientSq j (cutoffPowerDerivative j k η dη) ≤
      2 * Real.exp (2 * k * j.1) * (axialPair 1 dη dη + k^2 * η^2 * ordinaryGraphGradientSq j j.2.1) := by
  let d := (1 + slopeNormSq 1 j)⁻¹
  let z := j.2.1
  let e := Real.exp (k * j.1)
  have hd : 0 ≤ d := inv_nonneg.mpr (by linarith only [show 0 ≤ slopeNormSq 1 j from le_max_left _ _])
  have hd' : d ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [show 0 ≤ slopeNormSq 1 j from le_max_left _ _])
  have he : e^2 = Real.exp (2 * k * j.1) := by
    change Real.exp (k * j.1)^2 = _
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [ordinary_graph_gradient_axial j ha, ordinary_graph_gradient_axial j ha, ← he]
  change axialPair d (cutoffPowerDerivative j k η dη) (cutoffPowerDerivative j k η dη) ≤
    2 * e^2 * (axialPair 1 dη dη + k^2 * η^2 * axialPair d z z)
  have hdir (i : SpatialIndex) : (dη i + k * η * z i)^2 ≤ 2 * ((dη i)^2 + k^2 * η^2 * (z i)^2) := by
    nlinarith only [sq_nonneg (dη i - k * η * z i)]
  have hsum : d * (dη 0 + k * η * z 0)^2 + (dη 1 + k * η * z 1)^2 + (dη 2 + k * η * z 2)^2 ≤
      2 * (axialPair 1 dη dη + k^2 * η^2 * axialPair d z z) := by
    dsimp only [axialPair]
    nlinarith only [mul_le_mul_of_nonneg_left (hdir 0) hd, hdir 1, hdir 2,
      mul_le_mul_of_nonneg_right hd' (sq_nonneg (dη 0))]
  have hh := mul_le_mul_of_nonneg_left hsum (sq_nonneg e)
  change d * (e * (dη 0 + k * η * z 0)) * _ + (e * (dη 1 + k * η * z 1)) * _ +
    (e * (dη 2 + k * η * z 2)) * _ ≤ _
  dsimp only [cutoffPowerDerivative, z, e] at hh ⊢
  linarith only [hh]

theorem ordinaryGraphGradientSq_nonneg (j : Input) (X : CartesianPoint)
    (ha : ∀ i ≠ (0 : SpatialIndex), j.2.2.1 i = 0) : 0 ≤ ordinaryGraphGradientSq j X := by
  rw [ordinary_graph_gradient_axial j ha]
  have hd : 0 ≤ (1 + slopeNormSq 1 j)⁻¹ := inv_nonneg.mpr (by linarith only [show 0 ≤ slopeNormSq 1 j from le_max_left _ _])
  dsimp only [axialPair]
  nlinarith only [mul_nonneg hd (sq_nonneg (X 0)), sq_nonneg (X 1), sq_nonneg (X 2)]

/-- One local power gain in graph measure. The first-order geometric
Sobolev inequality is used only for the fourth power of the cutoff test.
The preceding energy theorem provides the integral estimate for the same
power and cutoff whenever its canonical weak balance holds. -/
theorem graph_power_gain_from_first_order {X : Type*} [MeasurableSpace X] (γ : Measure X)
    (j : X → Input) (K : X → CovariantTensor) (η H : X → ℝ) (dη : X → CartesianPoint)
    (scale k A B S : ℝ) (hs : 0 < scale) (hk : 1 ≤ k) (hA : 0 ≤ A) (hS : 0 ≤ S) :
    let Q := fun x => quadratic 1 (K x) scale hs (j x)
    let v := fun x => η x * Real.exp (k * (j x).1)
    let energy := fun x => Real.exp (2 * k * (j x).1) * (η x)^2 *
      (Q x + k * ordinaryGraphGradientSq (j x) (j x).2.1)
    let cost := fun x => Real.exp (2 * k * (j x).1) * ((η x)^2 + axialPair 1 (dη x) (dη x))
    let e := fun x => 16 * ordinaryGraphGradientSq (j x) (cutoffPowerDerivative (j x) k (η x) (dη x)) +
      (H x)^2 * (v x)^2
    (∀ᵐ x ∂γ, (∀ i ≠ (0 : SpatialIndex), (j x).2.2.1 i = 0) ∧ 0 ≤ Q x ∧ (H x)^2 ≤ A * (1 + Q x)) →
    AEStronglyMeasurable v γ → Integrable (fun x => (v x)^6) γ → AEStronglyMeasurable e γ →
    Integrable energy γ → Integrable cost γ → (∫ x, energy x ∂γ) ≤ B * k * ∫ x, cost x ∂γ →
    (∫ x, (v x)^6 ∂γ) ^ (2 / 3 : ℝ) ≤ S * ∫ x, |v x|^3 * Real.sqrt (e x) ∂γ →
    (∫ x, (v x)^6 ∂γ) ^ (1 / 3 : ℝ) ≤ S^2 * (32 + A) * (1 + B) * k^2 * ∫ x, cost x ∂γ := by
  intro Q v energy cost e hgeom hv h6 hmeas hie hic hcacc hms
  let L := 32 + A
  have hL : 0 ≤ L := by dsimp only [L]; linarith only [hA]
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  have hpt : ∀ᵐ x ∂γ, (0 ≤ e x ∧ e x ≤ L * cost x + (L * k) * energy x) ∧ 0 ≤ cost x := by
    filter_upwards [hgeom] with x hx
    obtain ⟨ha, hQ, hH⟩ := hx
    let F := Real.exp (2 * k * (j x).1)
    let V := ordinaryGraphGradientSq (j x) (j x).2.1
    let U := ordinaryGraphGradientSq (j x) (cutoffPowerDerivative (j x) k (η x) (dη x))
    let g := axialPair 1 (dη x) (dη x)
    have hg : 0 ≤ g := by dsimp only [g, axialPair]; nlinarith only [sq_nonneg (dη x 0), sq_nonneg (dη x 1), sq_nonneg (dη x 2)]
    have hF : 0 ≤ F := (Real.exp_pos _).le
    have hV : 0 ≤ V := ordinaryGraphGradientSq_nonneg _ _ ha
    have hU : 0 ≤ U := ordinaryGraphGradientSq_nonneg _ _ ha
    have hv2 : (v x)^2 = F * (η x)^2 := by
      change (η x * Real.exp (k * (j x).1))^2 = _
      have hexp : Real.exp (k * (j x).1)^2 = F := by
        change _ = Real.exp (2 * k * (j x).1)
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [mul_pow, hexp, mul_comm]
    have hg' := cutoff_power_graph_gradient_le (j x) k (η x) (dη x) ha
    change U ≤ 2 * F * (g + k^2 * (η x)^2 * V) at hg'
    have hEF : 0 ≤ F * (η x)^2 := mul_nonneg hF (sq_nonneg _)
    refine ⟨⟨add_nonneg (mul_nonneg (by norm_num) hU) (mul_nonneg (sq_nonneg _) (sq_nonneg _)), ?_⟩,
      mul_nonneg hF (add_nonneg (sq_nonneg _) hg)⟩
    change 16 * U + (H x)^2 * (v x)^2 ≤ (32 + A) * (F * ((η x)^2 + g)) +
      ((32+A)*k) * (F * (η x)^2 * (Q x + k*V))
    rw [hv2]
    nlinarith only [hg', mul_le_mul_of_nonneg_right hH hEF,
      mul_nonneg (mul_nonneg hA hF) hg, hEF, mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hk) hA) hEF) hQ,
      mul_nonneg (mul_nonneg hk₀.le hEF) hQ, mul_nonneg (mul_nonneg (mul_nonneg hA (sq_nonneg k)) hEF) hV]
  have him : Integrable (fun x => L * cost x + (L * k) * energy x) γ :=
    (hic.const_mul L).add (hie.const_mul (L * k))
  have hi : Integrable e γ := him.mono' hmeas
    (hpt.mono fun x h => by simpa only [Real.norm_eq_abs, abs_of_nonneg h.1.1] using h.1.2)
  have hSob := sixth_power_from_first_order γ v e S hS hv h6 hi (hpt.mono fun _ hx => hx.1.1) hms
  have hI := integral_mono_ae hi him (hpt.mono fun _ hx => hx.1.2)
  rw [integral_add (hic.const_mul _) (hie.const_mul _), integral_const_mul, integral_const_mul] at hI
  have hc₀ : 0 ≤ ∫ x, cost x ∂γ := integral_nonneg_of_ae (hpt.mono fun _ hx => hx.2)
  have hk₂ : 1 ≤ k^2 := by nlinarith only [hk, mul_nonneg hk₀.le (sub_nonneg.mpr hk)]
  apply hSob.trans
  change S^2 * _ ≤ S^2 * L * (1 + B) * k^2 * _
  have hfin : (∫ x, e x ∂γ) ≤ L * (1+B) * k^2 * ∫ x, cost x ∂γ := by
    nlinarith only [hI, mul_le_mul_of_nonneg_left hcacc (mul_nonneg hL hk₀.le),
      mul_le_mul_of_nonneg_right hk₂ (mul_nonneg hL hc₀)]
  linarith only [mul_le_mul_of_nonneg_left hfin (sq_nonneg S)]

end JSPPenrose.FixedProfileJet

