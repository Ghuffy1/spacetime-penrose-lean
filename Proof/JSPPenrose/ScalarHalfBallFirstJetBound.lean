module

public import JSPPenrose.WeakH1EvenExtension
public import JSPPenrose.ScalarH3FirstJetBound
public import JSPPenrose.CompactCoordinateCover

/-!
One-sided H2 bounds give a uniform Holder bound up to the flat boundary.
Each first weak derivative is extended evenly for the H1-to-L6 step.
The scalar itself is then extended evenly with its signed weak gradient
for Morrey's inequality. Applying this construction separately to the
scalar and to its actual first derivatives gives a first-jet bound.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators NNReal ENNReal Topology ContDiff Manifold
open EllipticPdes.Sobolev EllipticPdes.Embedding

namespace NeumannReflection

theorem memLp_signedExtension_eLpNorm_le_on_ball
    (normal : SpatialIndex) (sign radius : ℝ) (hsign : |sign| = 1)
    (base : SpatialPoint) (hbase : base normal = 0)
    (exponent : ℝ≥0∞) (hexponent : 1 ≤ exponent) {function : SpatialPoint → ℝ}
    (hfunction : MemLp function exponent
      (volume.restrict (ball base radius ∩ upperHalfSpace normal))) :
    MemLp (signedExtension normal sign function) exponent (volume.restrict (ball base radius)) ∧
      eLpNorm (signedExtension normal sign function) exponent (volume.restrict (ball base radius)) ≤
        2 * eLpNorm function exponent (volume.restrict (ball base radius ∩ upperHalfSpace normal)) := by
  let region := ball base radius
  have hregion : MeasurableSet region := isOpen_ball.measurableSet
  have hlocalized : MemLp (region.indicator function) exponent (volume.restrict (upperHalfSpace normal)) := by
    apply (memLp_indicator_iff_restrict (hregion.nullMeasurableSet.mono Measure.restrict_le_self)).mpr
    simpa only [Measure.restrict_restrict hregion, Set.inter_comm] using hfunction
  have hnorm := EllipticPdes.Extension.eLpNorm_signedExt_le hexponent hsign hlocalized.aestronglyMeasurable
  have hhalfSpace : EllipticPdes.Extension.halfSpace normal = upperHalfSpace normal := rfl
  rw [hhalfSpace] at hnorm
  have hequality : EllipticPdes.Extension.signedExt normal sign (region.indicator function) =
      region.indicator (signedExtension normal sign function) :=
    signedExtension_indicator_ball normal sign radius base hbase function
  rw [hequality] at hnorm
  have hfullIndicator : eLpNorm (region.indicator (signedExtension normal sign function)) exponent volume =
      eLpNorm (signedExtension normal sign function) exponent (volume.restrict region) :=
    eLpNorm_indicator_eq_eLpNorm_restrict hregion.nullMeasurableSet
  have hupperIndicator : eLpNorm (region.indicator function) exponent (volume.restrict (upperHalfSpace normal)) =
      eLpNorm function exponent ((volume.restrict (upperHalfSpace normal)).restrict region) :=
    eLpNorm_indicator_eq_eLpNorm_restrict (hregion.nullMeasurableSet.mono Measure.restrict_le_self)
  rw [hfullIndicator, hupperIndicator] at hnorm
  have hnorm' : eLpNorm (signedExtension normal sign function) exponent (volume.restrict region) ≤
      2 * eLpNorm function exponent (volume.restrict (region ∩ upperHalfSpace normal)) := by
    simpa only [Measure.restrict_restrict hregion, Set.inter_comm] using hnorm
  refine ⟨memLp_iff.mpr (hnorm'.trans_lt ?_), hnorm'⟩
  exact ENNReal.mul_lt_top (by norm_num) hfunction.eLpNorm_lt_top

theorem evenExtension_continuousOn_ball
    (normal : SpatialIndex) (radius : ℝ) (base : SpatialPoint) (hbase : base normal = 0)
    {function : SpatialPoint → ℝ}
    (hfunction : ContinuousOn function (ball base radius ∩ {point : SpatialPoint | 0 ≤ point normal})) :
    ContinuousOn (evenExtension normal function) (ball base radius) := by
  rw [evenExtension_eq_comp_fold]
  refine hfunction.comp (foldUpper_lipschitzWith normal).continuous.continuousOn ?_
  intro point hpoint
  refine ⟨?_, foldUpper_nonneg normal point⟩
  by_cases hnonnegative : 0 ≤ point normal
  · simpa only [foldUpper, ite_eq_left hnonnegative] using hpoint
  · simpa only [foldUpper, ite_eq_right hnonnegative, mem_ball,
      reflection_dist_center normal base hbase] using hpoint

end NeumannReflection

open NeumannReflection

theorem exists_uniform_evenExtension_holder_of_halfBall_weakH2
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius) :
    ∃ constant : ℝ≥0, ∀ (function : SpatialPoint → ℝ)
      (first : SpatialIndex → SpatialPoint → ℝ)
      (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ),
      ContinuousOn function (ball base outerRadius ∩ {point : SpatialPoint | 0 ≤ point normal}) →
      HasWeakGradOn (ball base outerRadius ∩ upperHalfSpace normal) function first →
      (∀ i, HasWeakGradOn (ball base outerRadius ∩ upperHalfSpace normal) (first i) (second i)) →
      MemLp function 2 (volume.restrict (ball base outerRadius ∩ upperHalfSpace normal)) →
      (∀ i, MemLp (first i) 2 (volume.restrict (ball base outerRadius ∩ upperHalfSpace normal))) →
      (∀ i j, MemLp (second i j) 2 (volume.restrict (ball base outerRadius ∩ upperHalfSpace normal))) →
      ∀ bound : ℝ≥0,
      (∀ i, eLpNorm (first i) 2 (volume.restrict (ball base outerRadius ∩ upperHalfSpace normal)) ≤ bound) →
      (∀ i j, eLpNorm (second i j) 2 (volume.restrict (ball base outerRadius ∩ upperHalfSpace normal)) ≤ bound) →
      HolderOnWith (constant * bound) (1 / 2 : ℝ≥0) (evenExtension normal function) (ball base radius) := by
  let middle := (radius + outerRadius) / 2
  have hmiddle : 0 < middle := by dsimp only [middle]; linarith
  have hradiusMiddle : radius < middle := by dsimp only [middle]; linarith
  have hmiddleOuter : middle < outerRadius := by dsimp only [middle]; linarith
  obtain ⟨sobolevConstant, hsobolev⟩ := exists_eLpNorm_six_le base hradius hradiusMiddle
  obtain ⟨morreyConstant, hmorrey⟩ := morrey_ball (d := 3) (p := 6) (by norm_num)
    (by norm_num) base hradius
  let constant : ℝ≥0 := morreyConstant * 3 * (16 * sobolevConstant)
  refine ⟨constant, ?_⟩
  intro function first second hcontinuous hweak hweakFirst hmem hfirstMem hsecondMem bound hfirstBound hsecondBound
  have hsubsetMiddle : ball base middle ∩ upperHalfSpace normal ⊆
      ball base outerRadius ∩ upperHalfSpace normal := by
    intro point hpoint
    exact ⟨ball_subset_ball hmiddleOuter.le hpoint.1, hpoint.2⟩
  have hextensionL2 (value : SpatialPoint → ℝ)
      (hvalue : MemLp value 2 (volume.restrict (ball base outerRadius ∩ upperHalfSpace normal)))
      (hvalueBound : eLpNorm value 2
        (volume.restrict (ball base outerRadius ∩ upperHalfSpace normal)) ≤ bound)
      (sign : ℝ) (hsign : |sign| = 1) :
      MemLp (signedExtension normal sign value) 2 (volume.restrict (ball base middle)) ∧
        eLpNorm (signedExtension normal sign value) 2 (volume.restrict (ball base middle)) ≤
          ((2 * bound : ℝ≥0) : ℝ≥0∞) := by
    obtain ⟨hmem', hnorm'⟩ := memLp_signedExtension_eLpNorm_le_on_ball normal sign middle hsign base hbase
      2 (by norm_num) (MemLp.mono_measure (Measure.restrict_mono_set volume hsubsetMiddle) hvalue)
    refine ⟨hmem', hnorm'.trans ?_⟩
    have hrestricted := (eLpNorm_mono_measure value (Measure.restrict_mono_set volume hsubsetMiddle)).trans hvalueBound
    simpa only [ENNReal.coe_mul, ENNReal.coe_ofNat] using mul_le_mul_right hrestricted (2 : ℝ≥0∞)
  have hfirstSix (i : SpatialIndex) :
      MemLp (first i) 6 (volume.restrict (ball base radius ∩ upperHalfSpace normal)) ∧
        eLpNorm (first i) 6 (volume.restrict (ball base radius ∩ upperHalfSpace normal)) ≤
          ((8 * sobolevConstant * bound : ℝ≥0) : ℝ≥0∞) := by
    obtain ⟨hfirstExtended, hfirstNorm⟩ := hextensionL2 (first i) (hfirstMem i) (hfirstBound i) 1 (by norm_num)
    have hsecondExtended (j : SpatialIndex) := hextensionL2 (second i j) (hsecondMem i j)
      (hsecondBound i j) (reflectionSign normal j) (abs_reflectionSign normal j)
    have hweakExtended := hasWeakGradOn_evenExtension_on_innerBall normal base hbase outerRadius middle
      hmiddle hmiddleOuter (hfirstMem i) (hsecondMem i) (hweakFirst i)
    obtain ⟨hfirstSixFull, hfirstNormFull⟩ := hsobolev (evenExtension normal (first i))
      (gradientExtension normal (second i)) hfirstExtended (fun j => (hsecondExtended j).1) hweakExtended
    have hnormSum : eLpNorm (evenExtension normal (first i)) 2 (volume.restrict (ball base middle)) +
        ∑ j, eLpNorm (gradientExtension normal (second i) j) 2 (volume.restrict (ball base middle)) ≤
          (4 : ℝ≥0∞) * ((2 * bound : ℝ≥0) : ℝ≥0∞) := by
      have hfour : ((3 : ℕ) : ℝ≥0∞) + 1 = 4 := by norm_num
      simpa only [evenExtension, gradientExtension, hfour] using
        add_sum_le_of_le hfirstNorm (fun j => (hsecondExtended j).2)
    have hfullBound : eLpNorm (evenExtension normal (first i)) 6 (volume.restrict (ball base radius)) ≤
        ((8 * sobolevConstant * bound : ℝ≥0) : ℝ≥0∞) := by
      calc
        _ ≤ (sobolevConstant : ℝ≥0∞) * (4 * ((2 * bound : ℝ≥0) : ℝ≥0∞)) :=
          hfirstNormFull.trans (mul_le_mul_right hnormSum _)
        _ = _ := by push_cast; ring
    have hsubsetUpper : ball base radius ∩ upperHalfSpace normal ⊆ ball base radius := Set.inter_subset_left
    have hrestricted := MemLp.mono_measure (Measure.restrict_mono_set volume hsubsetUpper) hfirstSixFull
    have heq : evenExtension normal (first i) =ᵐ[volume.restrict (ball base radius ∩ upperHalfSpace normal)] first i :=
      ae_restrict_of_forall_mem (isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal))
        fun point hpoint => signedExtension_of_nonneg normal 1 (first i) hpoint.2.le
    refine ⟨hrestricted.ae_eq heq, ?_⟩
    rw [← eLpNorm_congr_ae heq]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hsubsetUpper)).trans hfullBound
  have hgradientSix (i : SpatialIndex) := memLp_signedExtension_eLpNorm_le_on_ball normal
    (reflectionSign normal i) radius (abs_reflectionSign normal i) base hbase 6 (by norm_num) (hfirstSix i).1
  have hgradientSixBound (i : SpatialIndex) :
      eLpNorm (gradientExtension normal first i) 6 (volume.restrict (ball base radius)) ≤
        ((16 * sobolevConstant * bound : ℝ≥0) : ℝ≥0∞) := by
    calc
      _ ≤ 2 * ((8 * sobolevConstant * bound : ℝ≥0) : ℝ≥0∞) :=
        (hgradientSix i).2.trans (mul_le_mul_right (hfirstSix i).2 2)
      _ = _ := by push_cast; ring
  have hsubset : ball base radius ∩ upperHalfSpace normal ⊆
      ball base outerRadius ∩ upperHalfSpace normal := by
    intro point hpoint
    exact ⟨ball_subset_ball hradii.le hpoint.1, hpoint.2⟩
  have hevenL2 := (memLp_signedExtension_eLpNorm_le_on_ball normal 1 radius (by norm_num) base hbase
    2 (by norm_num) (MemLp.mono_measure (Measure.restrict_mono_set volume hsubset) hmem)).1
  let : IsFiniteMeasure (volume.restrict (ball base radius)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall base radius).measure_lt_top⟩
  have hevenContinuous : ContinuousOn (evenExtension normal function) (ball base radius) :=
    evenExtension_continuousOn_ball normal radius base hbase (hcontinuous.mono (by
      intro point hpoint
      exact ⟨ball_subset_ball hradii.le hpoint.1, hpoint.2⟩))
  have hsix : ENNReal.ofReal (6 : ℝ) = 6 := by norm_num
  obtain ⟨representative, hae, hholder⟩ := hmorrey (evenExtension normal function)
    (gradientExtension normal first) (MemLp.integrable (by norm_num) hevenL2)
    (fun i => by rw [hsix]; simpa only [gradientExtension] using (hgradientSix i).1)
    (hasWeakGradOn_evenExtension_on_innerBall normal base hbase outerRadius radius hradius hradii
      hmem hfirstMem hweak)
  have hconstant : HolderOnWith (constant * bound) (1 / 2 : ℝ≥0) representative (ball base radius) := by
    have hsum := sum_toNNReal_eLpNorm_le hgradientSixBound
    have hcoefficient : morreyConstant *
        ∑ i, (eLpNorm (gradientExtension normal first i) 6 (volume.restrict (ball base radius))).toNNReal ≤
          constant * bound := by
      calc
        _ ≤ morreyConstant * (3 * (16 * sobolevConstant * bound)) := mul_le_mul_right hsum _
        _ = _ := by dsimp only [constant]; ring
    have hexponent : morreyExponent 3 6 = (1 / 2 : ℝ≥0) := by
      convert morreyExponent_two_mul (d := 3) (by norm_num) using 1 <;> norm_num
    rw [hsix] at hholder
    rw [hexponent] at hholder
    exact hholder.mono_const hcoefficient
  have hequal : EqOn representative (evenExtension normal function) (ball base radius) :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hae isOpen_ball
      (hconstant.continuousOn (by norm_num)) hevenContinuous
  intro firstPoint hfirstPoint lastPoint hlastPoint
  rw [← hequal hfirstPoint, ← hequal hlastPoint]
  exact hconstant firstPoint hfirstPoint lastPoint hlastPoint

theorem exists_uniform_halfBall_holder_sup_of_weakH2
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius) :
    ∃ holder : ℝ≥0, ∃ constant ≥ (0 : ℝ), ∀ (function : SpatialPoint → ℝ)
      (first : SpatialIndex → SpatialPoint → ℝ)
      (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ),
      ContinuousOn function (ball base outerRadius ∩ {point : SpatialPoint | 0 ≤ point normal}) →
      HasWeakGradOn (ball base outerRadius ∩ upperHalfSpace normal) function first →
      (∀ i, HasWeakGradOn (ball base outerRadius ∩ upperHalfSpace normal) (first i) (second i)) →
      MemLp function 2 (volume.restrict (ball base outerRadius ∩ upperHalfSpace normal)) →
      (∀ i, MemLp (first i) 2 (volume.restrict (ball base outerRadius ∩ upperHalfSpace normal))) →
      (∀ i j, MemLp (second i j) 2 (volume.restrict (ball base outerRadius ∩ upperHalfSpace normal))) →
      ∀ bound : ℝ≥0,
      eLpNorm function 2 (volume.restrict (ball base outerRadius ∩ upperHalfSpace normal)) ≤ bound →
      (∀ i, eLpNorm (first i) 2 (volume.restrict (ball base outerRadius ∩ upperHalfSpace normal)) ≤ bound) →
      (∀ i j, eLpNorm (second i j) 2 (volume.restrict (ball base outerRadius ∩ upperHalfSpace normal)) ≤ bound) →
      HolderOnWith (holder * bound) (1 / 2 : ℝ≥0) function
        (closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal}) ∧
      ∀ point ∈ closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal},
        ‖function point‖ ≤ constant * bound := by
  let middle := (radius + outerRadius) / 2
  have hmiddle : 0 < middle := by dsimp only [middle]; linarith
  have hradiusMiddle : radius < middle := by dsimp only [middle]; linarith
  have hmiddleOuter : middle < outerRadius := by dsimp only [middle]; linarith
  obtain ⟨holder, hholder⟩ := exists_uniform_evenExtension_holder_of_halfBall_weakH2
    normal base hbase hmiddle hmiddleOuter
  obtain ⟨supConstant, hsupNonnegative, hsup⟩ :=
    exists_uniform_sup_bound_of_holder_L2 base hradius hradiusMiddle (holder / 2)
  refine ⟨holder, 2 * supConstant, mul_nonneg (by norm_num) hsupNonnegative, ?_⟩
  intro function first second hcontinuous hweak hweakFirst hmem hfirstMem hsecondMem
    bound hvalueBound hfirstBound hsecondBound
  have hholderEven := hholder function first second hcontinuous hweak hweakFirst hmem hfirstMem hsecondMem
    bound hfirstBound hsecondBound
  have hsubset : ball base middle ∩ upperHalfSpace normal ⊆ ball base outerRadius ∩ upperHalfSpace normal := by
    intro point hpoint
    exact ⟨ball_subset_ball hmiddleOuter.le hpoint.1, hpoint.2⟩
  obtain ⟨hmemEven, hnormEven⟩ := memLp_signedExtension_eLpNorm_le_on_ball normal 1 middle (by norm_num)
    base hbase 2 (by norm_num) (MemLp.mono_measure (Measure.restrict_mono_set volume hsubset) hmem)
  have hnormEven' : eLpNorm (evenExtension normal function) 2 (volume.restrict (ball base middle)) ≤
      ((2 * bound : ℝ≥0) : ℝ≥0∞) := by
    have hrestricted := (eLpNorm_mono_measure function (Measure.restrict_mono_set volume hsubset)).trans hvalueBound
    change eLpNorm (signedExtension normal 1 function) 2
      (volume.restrict (ball base middle)) ≤ ((2 * bound : ℝ≥0) : ℝ≥0∞)
    simpa only [ENNReal.coe_mul, ENNReal.coe_ofNat] using
      hnormEven.trans (mul_le_mul_right hrestricted 2)
  have hevenContinuous := evenExtension_continuousOn_ball normal middle base hbase
    (hcontinuous.mono (by
      intro point hpoint
      exact ⟨ball_subset_ball hmiddleOuter.le hpoint.1, hpoint.2⟩))
  have hholderEven' : HolderOnWith ((holder / 2) * (2 * bound)) (1 / 2 : ℝ≥0)
      (evenExtension normal function) (ball base middle) := by
    have hconstant : (holder / 2) * (2 * bound) = holder * bound := by
      rw [← mul_assoc, div_mul_cancel₀ _ (by norm_num)]
    rw [hconstant]
    exact hholderEven
  have hsupEven := hsup (evenExtension normal function) (2 * bound) hevenContinuous hmemEven hnormEven' hholderEven'
  constructor
  · intro firstPoint hfirstPoint lastPoint hlastPoint
    have hfirstBall : firstPoint ∈ ball base middle := closedBall_subset_ball hradiusMiddle hfirstPoint.1
    have hlastBall : lastPoint ∈ ball base middle := closedBall_subset_ball hradiusMiddle hlastPoint.1
    have hvalueFirst : evenExtension normal function firstPoint = function firstPoint :=
      signedExtension_of_nonneg normal 1 function hfirstPoint.2
    have hvalueLast : evenExtension normal function lastPoint = function lastPoint :=
      signedExtension_of_nonneg normal 1 function hlastPoint.2
    simpa only [hvalueFirst, hvalueLast] using hholderEven firstPoint hfirstBall lastPoint hlastBall
  · intro point hpoint
    have hvalue : evenExtension normal function point = function point :=
      signedExtension_of_nonneg normal 1 function hpoint.2
    have h := hsupEven point hpoint.1
    rw [hvalue] at h
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc, mul_left_comm, mul_comm] using h

theorem exists_uniform_halfBall_firstJet_bound_of_third_weak_derivatives
    (base : SpatialPoint) (hbase : base 0 = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius) :
    ∃ constant ≥ (0 : ℝ), ∀ (function : SpatialPoint → ℝ),
      ContDiffOn ℝ 1 function (closedBall base outerRadius ∩ range (𝓡∂ 3)) →
      ∀ (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
        (third : SpatialIndex → SpatialIndex → SpatialIndex → SpatialPoint → ℝ),
      let derivative := fun index point =>
        fderivWithin ℝ function (closedBall base outerRadius ∩ range (𝓡∂ 3)) point (spatialDirection index);
      (∀ i, HasWeakGradOn (ball base outerRadius ∩ upperHalfSpace 0) (derivative i) (second i)) →
      (∀ i j, HasWeakGradOn (ball base outerRadius ∩ upperHalfSpace 0) (second i j) (third i j)) →
      MemLp function 2 (volume.restrict (ball base outerRadius ∩ upperHalfSpace 0)) →
      (∀ i, MemLp (derivative i) 2 (volume.restrict (ball base outerRadius ∩ upperHalfSpace 0))) →
      (∀ i j, MemLp (second i j) 2 (volume.restrict (ball base outerRadius ∩ upperHalfSpace 0))) →
      (∀ i j k, MemLp (third i j k) 2 (volume.restrict (ball base outerRadius ∩ upperHalfSpace 0))) →
      ∀ bound : ℝ≥0,
      eLpNorm function 2 (volume.restrict (ball base outerRadius ∩ upperHalfSpace 0)) ≤ bound →
      (∀ i, eLpNorm (derivative i) 2 (volume.restrict (ball base outerRadius ∩ upperHalfSpace 0)) ≤ bound) →
      (∀ i j, eLpNorm (second i j) 2 (volume.restrict (ball base outerRadius ∩ upperHalfSpace 0)) ≤ bound) →
      (∀ i j k, eLpNorm (third i j k) 2 (volume.restrict (ball base outerRadius ∩ upperHalfSpace 0)) ≤ bound) →
      (∀ point ∈ closedBall base radius ∩ range (𝓡∂ 3),
        ‖scalarFirstJetWithin (closedBall base radius ∩ range (𝓡∂ 3)) function point‖ ≤ constant * bound) ∧
      ∀ first ∈ closedBall base radius ∩ range (𝓡∂ 3),
        ∀ last ∈ closedBall base radius ∩ range (𝓡∂ 3),
          dist (fderivWithin ℝ function (closedBall base radius ∩ range (𝓡∂ 3)) first)
              (fderivWithin ℝ function (closedBall base radius ∩ range (𝓡∂ 3)) last) ≤
            constant * bound * dist first last ^ (1 / 2 : ℝ) := by
  have houterRadius : 0 < outerRadius := hradius.trans hradii
  obtain ⟨holder, supConstant, hsupNonnegative, hholderSup⟩ :=
    exists_uniform_halfBall_holder_sup_of_weakH2 0 base hbase hradius hradii
  let constant : ℝ := 3 * (supConstant + holder)
  refine ⟨constant, by dsimp only [constant]; positivity, ?_⟩
  intro function hsmooth second third
  dsimp only
  intro hweakFirst hweakSecond hmem hfirstMem hsecondMem hthirdMem
    bound hvalueBound hfirstBound hsecondBound hthirdBound
  let outerDomain := closedBall base outerRadius ∩ range (𝓡∂ 3)
  let innerDomain := closedBall base radius ∩ range (𝓡∂ 3)
  let upper := ball base outerRadius ∩ upperHalfSpace 0
  let derivative := fun index point => fderivWithin ℝ function outerDomain point (spatialDirection index)
  have hbaseRange : base ∈ range (𝓡∂ 3) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hbase.ge
  have houterUnique : UniqueDiffOn ℝ outerDomain :=
    uniqueDiffOn_closedBall_inter_halfSpace hbaseRange houterRadius
  have hinnerUnique : UniqueDiffOn ℝ innerDomain :=
    uniqueDiffOn_closedBall_inter_halfSpace hbaseRange hradius
  have hupperOpen : IsOpen upper := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hupperOuter : upper ⊆ outerDomain := by
    intro point hpoint
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0 ≤ point 0
    have hpositive : 0 < point 0 := hpoint.2
    exact hpositive.le
  have hinnerOuter : innerDomain ⊆ outerDomain := by
    intro point hpoint
    exact ⟨closedBall_subset_closedBall hradii.le hpoint.1, hpoint.2⟩
  have hderivativeContinuous (index : SpatialIndex) : ContinuousOn (derivative index) outerDomain :=
    (hsmooth.continuousOn_fderivWithin houterUnique le_rfl).clm_apply continuousOn_const
  have hderivativeEq (index : SpatialIndex) : EqOn (derivative index) (partialD index function) upper := by
    intro point hpoint
    change fderivWithin ℝ function outerDomain point (spatialDirection index) = _
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (hupperOpen.mem_nhds hpoint) hupperOuter)]
    rfl
  have hweakValue : HasWeakGradOn upper function derivative := by
    have h := hasWeakGradOn_of_coordinate_contDiffOn hupperOpen (hsmooth.mono hupperOuter)
    apply h.congr_ae EventuallyEq.rfl
    intro index
    exact ae_restrict_of_forall_mem hupperOpen.measurableSet fun point hpoint =>
      (hderivativeEq index hpoint).symm
  have hcontinuousValue : ContinuousOn function
      (ball base outerRadius ∩ {point : SpatialPoint | 0 ≤ point 0}) := by
    apply hsmooth.continuousOn.mono
    intro point hpoint
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    simpa only [range_modelWithCornersEuclideanHalfSpace] using hpoint.2
  have hcontinuousFirst (index : SpatialIndex) : ContinuousOn (derivative index)
      (ball base outerRadius ∩ {point : SpatialPoint | 0 ≤ point 0}) := by
    apply (hderivativeContinuous index).mono
    intro point hpoint
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    simpa only [range_modelWithCornersEuclideanHalfSpace] using hpoint.2
  have hvalueEstimates := hholderSup function derivative second hcontinuousValue hweakValue hweakFirst
    hmem hfirstMem hsecondMem bound hvalueBound hfirstBound hsecondBound
  have hfirstEstimates (index : SpatialIndex) := hholderSup (derivative index) (second index) (third index)
    (hcontinuousFirst index) (hweakFirst index) (hweakSecond index) (hfirstMem index) (hsecondMem index)
    (hthirdMem index) bound (hfirstBound index) (hsecondBound index) (hthirdBound index)
  have hinnerClosed : innerDomain = closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0} := by
    simp only [innerDomain, range_modelWithCornersEuclideanHalfSpace]
  have hderivativeWithin (point : SpatialPoint) (hpoint : point ∈ innerDomain) :
      fderivWithin ℝ function innerDomain point = fderivWithin ℝ function outerDomain point :=
    fderivWithin_subset hinnerOuter (hinnerUnique point hpoint)
      (hsmooth.differentiableOn one_ne_zero point (hinnerOuter hpoint))
  constructor
  · intro point hpoint
    have hvalue : ‖function point‖ ≤ supConstant * bound := by
      exact hvalueEstimates.2 point (hinnerClosed ▸ hpoint)
    have hfirst : ‖fderivWithin ℝ function innerDomain point‖ ≤ 3 * supConstant * bound := by
      rw [hderivativeWithin point hpoint]
      calc
        _ ≤ ∑ i, ‖fderivWithin ℝ function outerDomain point (EuclideanSpace.single i 1)‖ :=
          norm_le_sum_norm_apply_single _
        _ ≤ ∑ _ : SpatialIndex, supConstant * (bound : ℝ) := by
          apply Finset.sum_le_sum
          intro index _
          exact (hfirstEstimates index).2 point (hinnerClosed ▸ hpoint)
        _ = _ := by simp; ring
    change max ‖function point‖ ‖fderivWithin ℝ function innerDomain point‖ ≤ _
    apply max_le
    · exact hvalue.trans (mul_le_mul_of_nonneg_right
        (by dsimp only [constant]; nlinarith [holder.coe_nonneg]) bound.coe_nonneg)
    · exact hfirst.trans (mul_le_mul_of_nonneg_right
        (by dsimp only [constant]; nlinarith [holder.coe_nonneg]) bound.coe_nonneg)
  · intro first hfirst last hlast
    rw [hderivativeWithin first hfirst, hderivativeWithin last hlast, dist_eq_norm]
    have hcomponent (index : SpatialIndex) :
        ‖(fderivWithin ℝ function outerDomain first - fderivWithin ℝ function outerDomain last)
          (EuclideanSpace.single index 1)‖ ≤
        (holder : ℝ) * (bound : ℝ) * dist first last ^ (1 / 2 : ℝ) := by
      simpa only [derivative, partialD, spatialDirection, dist_eq_norm, _root_.sub_apply,
        NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
        (hfirstEstimates index).1.dist_le (hinnerClosed ▸ hfirst) (hinnerClosed ▸ hlast)
    calc
      _ ≤ ∑ index, ‖(fderivWithin ℝ function outerDomain first -
          fderivWithin ℝ function outerDomain last) (EuclideanSpace.single index 1)‖ :=
        norm_le_sum_norm_apply_single _
      _ ≤ ∑ _ : SpatialIndex, (holder : ℝ) * (bound : ℝ) * dist first last ^ (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun index _ => hcomponent index
      _ = 3 * (holder : ℝ) * (bound : ℝ) * dist first last ^ (1 / 2 : ℝ) := by simp; ring
      _ ≤ constant * bound * dist first last ^ (1 / 2 : ℝ) := by
        apply mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
        apply mul_le_mul_of_nonneg_right ?_ bound.coe_nonneg
        dsimp only [constant]
        linarith

end

end JSPPenrose
