module

public import JSPPenrose.EmbeddedSurface
public import EllipticPdes.Embedding.GagliardoNirenberg
public import EllipticPdes.Embedding.Morrey

/-!
Actual L2 weak derivatives through order two in dimension two give a
quantitative Holder representative on a smaller ball.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators NNReal ENNReal Topology ContDiff
open EllipticPdes.Sobolev EllipticPdes.Embedding

theorem exists_uniform_holder_representative_of_weakH2
    (center : SurfacePoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius) :
    ∃ constant : ℝ≥0, ∀ (function : SurfacePoint → ℝ)
      (first : Fin 2 → SurfacePoint → ℝ)
      (second : Fin 2 → Fin 2 → SurfacePoint → ℝ),
      HasWeakGradOn (ball center outerRadius) function first →
      (∀ i, HasWeakGradOn (ball center outerRadius) (first i) (second i)) →
      MemLp function 2 (volume.restrict (ball center outerRadius)) →
      (∀ i, MemLp (first i) 2 (volume.restrict (ball center outerRadius))) →
      (∀ i j, MemLp (second i j) 2 (volume.restrict (ball center outerRadius))) →
      ∀ bound : ℝ≥0,
      (∀ i, eLpNorm (first i) 2 (volume.restrict (ball center outerRadius)) ≤ bound) →
      (∀ i j, eLpNorm (second i j) 2 (volume.restrict (ball center outerRadius)) ≤ bound) →
      ∃ representative : SurfacePoint → ℝ,
        representative =ᵐ[volume.restrict (ball center radius)] function ∧
        HolderOnWith (constant * bound) (1 / 2 : ℝ≥0) representative (ball center radius) := by
  obtain ⟨sobolevConstant, hsobolev⟩ := exists_eLpNorm_four_le center hradius hradii
  obtain ⟨morreyConstant, hmorrey⟩ := morrey_ball (d := 2) (p := 4)
    (by norm_num) (by norm_num) center hradius
  let constant : ℝ≥0 := morreyConstant * 2 * (3 * sobolevConstant)
  refine ⟨constant, ?_⟩
  intro function first second hweak hweakFirst hfunction hfirst hsecond bound hfirstBound hsecondBound
  have hsubset : ball center radius ⊆ ball center outerRadius := ball_subset_ball hradii.le
  have hfirstFour (i : Fin 2) : MemLp (first i) 4 (volume.restrict (ball center radius)) ∧
      eLpNorm (first i) 4 (volume.restrict (ball center radius)) ≤
        ((3 * sobolevConstant * bound : ℝ≥0) : ℝ≥0∞) := by
    obtain ⟨hmem, hnorm⟩ := hsobolev (first i) (second i) (hfirst i) (hsecond i) (hweakFirst i)
    refine ⟨hmem, hnorm.trans ?_⟩
    have hsum : eLpNorm (first i) 2 (volume.restrict (ball center outerRadius)) +
        ∑ j, eLpNorm (second i j) 2 (volume.restrict (ball center outerRadius)) ≤
          (3 : ℝ≥0∞) * bound := by
      convert add_sum_le_of_le (hfirstBound i) (hsecondBound i) using 1 <;> norm_num
    calc
      _ ≤ (sobolevConstant : ℝ≥0∞) * (3 * bound) := mul_le_mul_right hsum _
      _ = ((3 * sobolevConstant * bound : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
  obtain ⟨representative, hae, hholder⟩ := hmorrey function first
    ((hfunction.mono_measure (Measure.restrict_mono hsubset le_rfl)).integrable (by norm_num))
    (fun i => by simpa using (hfirstFour i).1) (hweak.mono hsubset)
  have hestimate := sum_toNNReal_eLpNorm_le (fun i => (hfirstFour i).2)
  have hcoefficient : morreyConstant *
      ∑ i, (eLpNorm (first i) 4 (volume.restrict (ball center radius))).toNNReal ≤
      constant * bound := by
    calc
      _ ≤ morreyConstant * (2 * (3 * sobolevConstant * bound)) := mul_le_mul_right hestimate _
      _ = constant * bound := by dsimp [constant]; ring
  have hexponent : morreyExponent 2 4 = (1 / 2 : ℝ≥0) := by
    convert morreyExponent_two_mul (d := 2) (by norm_num) using 1 <;> norm_num
  have hfour : ENNReal.ofReal (4 : ℝ) = 4 := by norm_num
  rw [hfour, hexponent] at hholder
  exact ⟨representative, hae, hholder.mono_const hcoefficient⟩

theorem exists_uniform_sup_bound_of_holder_L2
    (center : SurfacePoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius) (holder : ℝ≥0) :
    ∃ constant ≥ (0 : ℝ), ∀ (function : SurfacePoint → ℝ) (bound : ℝ≥0),
      ContinuousOn function (ball center outerRadius) →
      MemLp function 2 (volume.restrict (ball center outerRadius)) →
      eLpNorm function 2 (volume.restrict (ball center outerRadius)) ≤ bound →
      HolderOnWith (holder * bound) (1 / 2 : ℝ≥0) function (ball center outerRadius) →
      ∀ point ∈ closedBall center radius, ‖function point‖ ≤ constant * bound := by
  let region := closedBall center radius
  have hcompact : IsCompact region := isCompact_closedBall _ _
  have hsubset : region ⊆ ball center outerRadius := closedBall_subset_ball hradii
  letI : IsFiniteMeasure (volume.restrict region) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hcompact.measure_lt_top⟩
  have hpositive : 0 < volume region :=
    (isOpen_ball.measure_pos volume ⟨center, mem_ball_self hradius⟩).trans_le
      (measure_mono ball_subset_closedBall)
  letI : NeZero (volume.restrict region) :=
    ⟨fun hzero => hpositive.ne' (Measure.restrict_eq_zero.mp hzero)⟩
  let one : Lp ℝ 2 (volume.restrict region) := Lp.const 2 (volume.restrict region) 1
  have honePositive : 0 < ‖one‖ := by
    dsimp [one]
    rw [Lp.norm_const (p := 2) (μ := volume.restrict region) (c := (1 : ℝ)) (by norm_num)]
    simp only [norm_one, one_mul]
    apply Real.rpow_pos_of_pos
    change 0 < (volume.restrict region Set.univ).toReal
    rw [Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos hpositive.ne' hcompact.measure_lt_top.ne
  let diameterPower : ℝ := (2 * radius) ^ (1 / 2 : ℝ)
  let constant := ‖one‖⁻¹ + (holder : ℝ) * diameterPower
  have hconstant : 0 ≤ constant := add_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (mul_nonneg holder.coe_nonneg (Real.rpow_nonneg (by positivity) _))
  refine ⟨constant, hconstant, ?_⟩
  intro function bound hcontinuous hmem hnorm hholder point hpoint
  obtain ⟨minimum, hminimum, hminimal⟩ := hcompact.exists_isMinOn
    ⟨center, mem_closedBall_self hradius.le⟩ ((hcontinuous.mono hsubset).norm)
  let restrictedMem : MemLp function 2 (volume.restrict region) :=
    hmem.mono_measure (Measure.restrict_mono hsubset le_rfl)
  have hlower : ‖function minimum‖ * ‖one‖ ≤ ‖restrictedMem.toLp function‖ := by
    have hcomparison : ‖‖function minimum‖ • one‖ ≤ ‖restrictedMem.toLp function‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [ae_restrict_mem hcompact.measurableSet,
        Lp.coeFn_smul ‖function minimum‖ one,
        (show (one : SurfacePoint → ℝ) =ᵐ[volume.restrict region] (fun _ => (1 : ℝ)) from
          Lp.coeFn_const (p := 2) (μ := volume.restrict region) (c := (1 : ℝ))),
        restrictedMem.coeFn_toLp] with other hother hsmul hone hvalue
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hone, hvalue, mul_one, norm_norm]
      exact hminimal hother
    simpa only [norm_smul, norm_norm] using hcomparison
  have hnormRestricted : ‖restrictedMem.toLp function‖ ≤ (bound : ℝ) := by
    rw [Lp.norm_toLp]
    have hnorm' := (eLpNorm_mono_measure function (Measure.restrict_mono hsubset le_rfl)).trans hnorm
    simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hnorm'
  have hminimumBound : ‖function minimum‖ ≤ (bound : ℝ) / ‖one‖ :=
    (le_div_iff₀ honePositive).mpr (hlower.trans hnormRestricted)
  have hdist : dist point minimum ≤ 2 * radius := by
    have hp := mem_closedBall.mp hpoint
    have hm := mem_closedBall.mp hminimum
    calc
      _ ≤ dist point center + dist center minimum := dist_triangle _ _ _
      _ ≤ radius + radius := add_le_add hp (by simpa only [dist_comm] using hm)
      _ = 2 * radius := by ring
  have hvariation : ‖function point - function minimum‖ ≤
      (holder : ℝ) * (bound : ℝ) * diameterPower := by
    have h := hholder.dist_le (hsubset hpoint) (hsubset hminimum)
    simp only [dist_eq_norm, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h
    have hdistNorm : ‖point - minimum‖ ≤ 2 * radius := by simpa only [dist_eq_norm] using hdist
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hdistNorm (by norm_num)) (by positivity))
  calc
    ‖function point‖ ≤ ‖function point - function minimum‖ + ‖function minimum‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ (holder : ℝ) * (bound : ℝ) * diameterPower + (bound : ℝ) / ‖one‖ :=
      add_le_add hvariation hminimumBound
    _ = constant * bound := by dsimp [constant]; ring

theorem exists_uniform_bounded_holder_representative_of_weakH2
    (center : SurfacePoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius) :
    ∃ (constant : ℝ) (_ : 0 ≤ constant) (holder : ℝ≥0),
      ∀ (function : SurfacePoint → ℝ) (first : Fin 2 → SurfacePoint → ℝ)
        (second : Fin 2 → Fin 2 → SurfacePoint → ℝ),
      HasWeakGradOn (ball center outerRadius) function first →
      (∀ i, HasWeakGradOn (ball center outerRadius) (first i) (second i)) →
      MemLp function 2 (volume.restrict (ball center outerRadius)) →
      (∀ i, MemLp (first i) 2 (volume.restrict (ball center outerRadius))) →
      (∀ i j, MemLp (second i j) 2 (volume.restrict (ball center outerRadius))) →
      ∀ bound : ℝ≥0,
      eLpNorm function 2 (volume.restrict (ball center outerRadius)) ≤ bound →
      (∀ i, eLpNorm (first i) 2 (volume.restrict (ball center outerRadius)) ≤ bound) →
      (∀ i j, eLpNorm (second i j) 2 (volume.restrict (ball center outerRadius)) ≤ bound) →
      ∃ representative : SurfacePoint → ℝ,
        representative =ᵐ[volume.restrict (ball center radius)] function ∧
        HolderOnWith (holder * bound) (1 / 2 : ℝ≥0) representative (closedBall center radius) ∧
        (∀ point ∈ closedBall center radius, ‖representative point‖ ≤ constant * bound) := by
  let middle := (radius + outerRadius) / 2
  have hmiddle : 0 < middle := by dsimp [middle]; linarith
  have hsmall : radius < middle := by dsimp [middle]; linarith
  have hlarge : middle < outerRadius := by dsimp [middle]; linarith
  obtain ⟨holder, hholder⟩ := exists_uniform_holder_representative_of_weakH2 center hmiddle hlarge
  obtain ⟨constant, hconstant, hsup⟩ := exists_uniform_sup_bound_of_holder_L2 center hradius hsmall holder
  refine ⟨constant, hconstant, holder, ?_⟩
  intro function first second hweak hweakFirst hfunction hfirst hsecond bound hfunctionBound hfirstBound hsecondBound
  obtain ⟨representative, hae, hregular⟩ := hholder function first second hweak hweakFirst
    hfunction hfirst hsecond bound hfirstBound hsecondBound
  have hsubset : ball center middle ⊆ ball center outerRadius := ball_subset_ball hlarge.le
  have hmem : MemLp representative 2 (volume.restrict (ball center middle)) :=
    (hfunction.mono_measure (Measure.restrict_mono hsubset le_rfl)).ae_eq hae.symm
  have hbound : eLpNorm representative 2 (volume.restrict (ball center middle)) ≤ bound := by
    rw [eLpNorm_congr_ae hae]
    exact (eLpNorm_mono_measure function (Measure.restrict_mono hsubset le_rfl)).trans hfunctionBound
  exact ⟨representative, ae_mono (Measure.restrict_mono (ball_subset_ball hsmall.le) le_rfl) hae,
    hregular.mono (closedBall_subset_ball hsmall),
    hsup representative bound (hregular.continuousOn (by norm_num)) hmem hbound hregular⟩

end

end JSPPenrose.SurfaceCalculus
