module

public import JSPPenrose.ScalarC1Compactness
public import JSPPenrose.ScalarInteriorH2
public import EllipticPdes.Embedding.GagliardoNirenberg
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
Quantitative first-jet bounds on a closed three-dimensional ball from
actual L2 weak derivative fields through order three on a larger ball.
The constants depend on the fixed balls and precede the scalar function.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators NNReal ENNReal Topology ContDiff
open EllipticPdes.Sobolev EllipticPdes.Embedding

theorem exists_uniform_holder_on_ball_of_second_weak_derivatives
    (center : SpatialPoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius) :
    ∃ constant : ℝ≥0, ∀ (function : SpatialPoint → ℝ)
      (first : SpatialIndex → SpatialPoint → ℝ)
      (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ),
      ContinuousOn function (ball center outerRadius) →
      HasWeakGradOn (ball center outerRadius) function first →
      (∀ i, HasWeakGradOn (ball center outerRadius) (first i) (second i)) →
      MemLp function 2 (volume.restrict (ball center outerRadius)) →
      (∀ i, MemLp (first i) 2 (volume.restrict (ball center outerRadius))) →
      (∀ i j, MemLp (second i j) 2 (volume.restrict (ball center outerRadius))) →
      ∀ bound : ℝ≥0,
      (∀ i, eLpNorm (first i) 2 (volume.restrict (ball center outerRadius)) ≤ bound) →
      (∀ i j, eLpNorm (second i j) 2 (volume.restrict (ball center outerRadius)) ≤ bound) →
      HolderOnWith (constant * bound) (1 / 2 : ℝ≥0) function (ball center radius) := by
  obtain ⟨sobolevConstant, hsobolev⟩ := exists_eLpNorm_six_le center hradius hradii
  obtain ⟨morreyConstant, hmorrey⟩ := morrey_ball (d := 3) (p := 6) (by norm_num)
    (by norm_num) center hradius
  let constant : ℝ≥0 := morreyConstant * 3 * (4 * sobolevConstant)
  refine ⟨constant, ?_⟩
  intro function first second hcontinuous hweak hweakFirst hmem hfirstMem hsecondMem bound hfirstBound hsecondBound
  have hsubset : ball center radius ⊆ ball center outerRadius := ball_subset_ball hradii.le
  have hfirstSix : ∀ i, MemLp (first i) 6 (volume.restrict (ball center radius)) ∧
      eLpNorm (first i) 6 (volume.restrict (ball center radius)) ≤
        ((4 * sobolevConstant * bound : ℝ≥0) : ℝ≥0∞) := by
    intro i
    obtain ⟨hmemSix, hnormSix⟩ := hsobolev (first i) (second i)
      (hfirstMem i) (hsecondMem i) (hweakFirst i)
    refine ⟨hmemSix, hnormSix.trans ?_⟩
    have hsum : eLpNorm (first i) 2 (volume.restrict (ball center outerRadius)) +
        ∑ j, eLpNorm (second i j) 2 (volume.restrict (ball center outerRadius)) ≤
          (4 : ℝ≥0∞) * bound := by
      convert add_sum_le_of_le (hfirstBound i) (hsecondBound i) using 1 <;> norm_num
    calc
      _ ≤ (sobolevConstant : ℝ≥0∞) * (4 * bound) := mul_le_mul_right hsum _
      _ = ((4 * sobolevConstant * bound : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
  obtain ⟨representative, hae, hholder⟩ := hmorrey function first
    ((hmem.mono_measure (Measure.restrict_mono hsubset le_rfl)).integrable (by norm_num))
    (by intro i; simpa using (hfirstSix i).1) (hweak.mono hsubset)
  have hconstant : HolderOnWith (constant * bound) (1 / 2 : ℝ≥0)
      representative (ball center radius) := by
    have hestimate := sum_toNNReal_eLpNorm_le (fun i => (hfirstSix i).2)
    have hcoefficient : morreyConstant *
        ∑ i, (eLpNorm (first i) 6 (volume.restrict (ball center radius))).toNNReal ≤
          constant * bound := by
      calc
        _ ≤ morreyConstant * (3 * (4 * sobolevConstant * bound)) :=
          mul_le_mul_right hestimate _
        _ = constant * bound := by dsimp [constant]; ring
    have hexponent : morreyExponent 3 6 = (1 / 2 : ℝ≥0) := by
      convert morreyExponent_two_mul (d := 3) (by norm_num) using 1 <;> norm_num
    have hexponentSix : ENNReal.ofReal (6 : ℝ) = 6 := by norm_num
    rw [hexponentSix] at hholder
    rw [hexponent] at hholder
    exact hholder.mono_const hcoefficient
  have hequal : EqOn representative function (ball center radius) :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hae isOpen_ball (hconstant.continuousOn (by norm_num))
      (hcontinuous.mono hsubset)
  intro firstPoint hfirstPoint secondPoint hsecondPoint
  rw [← hequal hfirstPoint, ← hequal hsecondPoint]
  exact hconstant firstPoint hfirstPoint secondPoint hsecondPoint

theorem exists_uniform_sup_bound_of_holder_L2
    (center : SpatialPoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius) (holder : ℝ≥0) :
    ∃ constant ≥ (0 : ℝ), ∀ (function : SpatialPoint → ℝ) (bound : ℝ≥0),
      ContinuousOn function (ball center outerRadius) →
      MemLp function 2 (volume.restrict (ball center outerRadius)) →
      eLpNorm function 2 (volume.restrict (ball center outerRadius)) ≤ bound →
      HolderOnWith (holder * bound) (1 / 2 : ℝ≥0) function (ball center outerRadius) →
      ∀ point ∈ closedBall center radius, ‖function point‖ ≤ constant * bound := by
  let region := closedBall center radius
  have hcompact : IsCompact region := isCompact_closedBall _ _
  have hsubset : region ⊆ ball center outerRadius := closedBall_subset_ball hradii
  have hfinite : IsFiniteMeasure (volume.restrict region) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hcompact.measure_lt_top⟩
  let := hfinite
  have hpositive : 0 < volume region :=
    (isOpen_ball.measure_pos volume ⟨center, mem_ball_self hradius⟩).trans_le
      (measure_mono ball_subset_closedBall)
  let : NeZero (volume.restrict region) :=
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
        (show (one : SpatialPoint → ℝ) =ᵐ[volume.restrict region] (fun _ => (1 : ℝ)) from
          Lp.coeFn_const (p := 2) (μ := volume.restrict region) (c := (1 : ℝ))),
        restrictedMem.coeFn_toLp] with other hother hsmul hone hfunction
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hone, hfunction, mul_one, norm_norm]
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

theorem exists_uniform_firstJet_bound_of_third_weak_derivatives
    (center : SpatialPoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius) :
    ∃ constant ≥ (0 : ℝ), ∀ (function : SpatialPoint → ℝ),
      ContDiffOn ℝ 1 function (ball center outerRadius) →
      ∀ (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
        (third : SpatialIndex → SpatialIndex → SpatialIndex → SpatialPoint → ℝ),
      (∀ i, HasWeakGradOn (ball center outerRadius) (partialD i function) (second i)) →
      (∀ i j, HasWeakGradOn (ball center outerRadius) (second i j) (third i j)) →
      MemLp function 2 (volume.restrict (ball center outerRadius)) →
      (∀ i, MemLp (partialD i function) 2 (volume.restrict (ball center outerRadius))) →
      (∀ i j, MemLp (second i j) 2 (volume.restrict (ball center outerRadius))) →
      (∀ i j k, MemLp (third i j k) 2 (volume.restrict (ball center outerRadius))) →
      ∀ bound : ℝ≥0,
      eLpNorm function 2 (volume.restrict (ball center outerRadius)) ≤ bound →
      (∀ i, eLpNorm (partialD i function) 2 (volume.restrict (ball center outerRadius)) ≤ bound) →
      (∀ i j, eLpNorm (second i j) 2 (volume.restrict (ball center outerRadius)) ≤ bound) →
      (∀ i j k, eLpNorm (third i j k) 2 (volume.restrict (ball center outerRadius)) ≤ bound) →
      (∀ point ∈ closedBall center radius,
        ‖scalarFirstJetWithin (closedBall center radius) function point‖ ≤ constant * bound) ∧
      ∀ first ∈ closedBall center radius, ∀ last ∈ closedBall center radius,
        dist (fderivWithin ℝ function (closedBall center radius) first)
            (fderivWithin ℝ function (closedBall center radius) last) ≤
          constant * bound * dist first last ^ (1 / 2 : ℝ) := by
  let middle := (radius + outerRadius) / 2
  have hmiddle : 0 < middle := by dsimp [middle]; linarith
  have hfirstMiddle : radius < middle := by dsimp [middle]; linarith
  have hmiddleOuter : middle < outerRadius := by dsimp [middle]; linarith
  obtain ⟨holder, hholder⟩ := exists_uniform_holder_on_ball_of_second_weak_derivatives
    center hmiddle hmiddleOuter
  obtain ⟨supConstant, hsupNonnegative, hsup⟩ :=
    exists_uniform_sup_bound_of_holder_L2 center hradius hfirstMiddle holder
  let constant : ℝ := 3 * (supConstant + holder)
  refine ⟨constant, by dsimp [constant]; positivity, ?_⟩
  intro function hsmooth second third hweakFirst hweakSecond hmem hfirstMem hsecondMem hthirdMem
    bound hvalueBound hfirstBound hsecondBound hthirdBound
  have hsubset : ball center middle ⊆ ball center outerRadius := ball_subset_ball hmiddleOuter.le
  have hclosed : closedBall center radius ⊆ ball center middle := closedBall_subset_ball hfirstMiddle
  have hclosedOuter := hclosed.trans hsubset
  have hfirstContinuous (i : SpatialIndex) : ContinuousOn (partialD i function) (ball center outerRadius) :=
    (hsmooth.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const
  have hvalueHolder := hholder function (fun i => partialD i function) second hsmooth.continuousOn
    (hasWeakGradOn_of_coordinate_contDiffOn isOpen_ball hsmooth) hweakFirst hmem hfirstMem hsecondMem
    bound hfirstBound hsecondBound
  have hfirstHolder (i : SpatialIndex) :
      HolderOnWith (holder * bound) (1 / 2 : ℝ≥0) (partialD i function) (ball center middle) :=
    hholder (partialD i function) (second i) (third i) (hfirstContinuous i)
      (hweakFirst i) (hweakSecond i) (hfirstMem i) (hsecondMem i) (hthirdMem i)
      bound (hsecondBound i) (hthirdBound i)
  have hvalueSup : ∀ point ∈ closedBall center radius, ‖function point‖ ≤ supConstant * bound :=
    hsup function bound (hsmooth.continuousOn.mono hsubset)
      (hmem.mono_measure (Measure.restrict_mono hsubset le_rfl))
      ((eLpNorm_mono_measure function (Measure.restrict_mono hsubset le_rfl)).trans hvalueBound) hvalueHolder
  have hfirstSup (i : SpatialIndex) :
      ∀ point ∈ closedBall center radius, ‖partialD i function point‖ ≤ supConstant * bound :=
    hsup (partialD i function) bound ((hfirstContinuous i).mono hsubset)
      ((hfirstMem i).mono_measure (Measure.restrict_mono hsubset le_rfl))
      ((eLpNorm_mono_measure (partialD i function)
        (Measure.restrict_mono hsubset le_rfl)).trans (hfirstBound i)) (hfirstHolder i)
  have hunique : UniqueDiffOn ℝ (closedBall center radius) := by
    apply uniqueDiffOn_convex (convex_closedBall _ _)
    refine ⟨center, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact mem_of_superset (ball_mem_nhds center hradius) ball_subset_closedBall
  have hderivative (point : SpatialPoint) (hpoint : point ∈ closedBall center radius) :
      fderivWithin ℝ function (closedBall center radius) point = fderiv ℝ function point := by
    have hdiff := (hsmooth.contDiffAt (isOpen_ball.mem_nhds (hclosedOuter hpoint))).differentiableAt
      one_ne_zero
    exact hdiff.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hunique point hpoint)
  constructor
  · intro point hpoint
    have hgradient : ‖fderiv ℝ function point‖ ≤ 3 * supConstant * bound := by
      calc
        _ ≤ ∑ i, ‖partialD i function point‖ := norm_le_sum_norm_apply_single _
        _ ≤ ∑ _ : SpatialIndex, supConstant * (bound : ℝ) :=
          Finset.sum_le_sum fun i _ => hfirstSup i point hpoint
        _ = 3 * supConstant * bound := by simp; ring
    change max ‖function point‖ ‖fderivWithin ℝ function (closedBall center radius) point‖ ≤ _
    rw [hderivative point hpoint]
    apply max_le
    · exact (hvalueSup point hpoint).trans (mul_le_mul_of_nonneg_right
        (by dsimp [constant]; nlinarith [holder.coe_nonneg]) bound.coe_nonneg)
    · exact hgradient.trans (mul_le_mul_of_nonneg_right
        (by dsimp [constant]; nlinarith [holder.coe_nonneg]) bound.coe_nonneg)
  · intro first hfirst last hlast
    rw [hderivative first hfirst, hderivative last hlast, dist_eq_norm]
    have hcomponent (i : SpatialIndex) :
        ‖(fderiv ℝ function first - fderiv ℝ function last) (EuclideanSpace.single i 1)‖ ≤
          (holder : ℝ) * (bound : ℝ) * dist first last ^ (1 / 2 : ℝ) := by
      simpa only [partialD, dist_eq_norm, _root_.sub_apply,
        NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
        (hfirstHolder i).dist_le (hclosed hfirst) (hclosed hlast)
    calc
      _ ≤ ∑ i, ‖(fderiv ℝ function first - fderiv ℝ function last) (EuclideanSpace.single i 1)‖ :=
        norm_le_sum_norm_apply_single _
      _ ≤ ∑ _ : SpatialIndex, (holder : ℝ) * (bound : ℝ) * dist first last ^ (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun i _ => hcomponent i
      _ = 3 * (holder : ℝ) * (bound : ℝ) * dist first last ^ (1 / 2 : ℝ) := by simp; ring
      _ ≤ constant * bound * dist first last ^ (1 / 2 : ℝ) := by
        apply mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
        apply mul_le_mul_of_nonneg_right ?_ bound.coe_nonneg
        dsimp [constant]
        linarith

end

end JSPPenrose
