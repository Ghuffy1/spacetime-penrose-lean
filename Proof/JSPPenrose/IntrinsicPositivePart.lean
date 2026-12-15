module

public import JSPPenrose.IntrinsicSmoothChain
public import JSPPenrose.IntrinsicCompositionPairing
public import JSPPenrose.SmoothPositivePartApproximation

/-!
Positive-part truncation in the intrinsic H1 completion. Smooth
one-sided scalar approximations converge in value and gradient through
dominated L2 convergence. The completed gradient-difference chain rule
then proves that these approximations are Cauchy in the intrinsic norm.
The limiting element has the expected value, superlevel gradient
magnitude, and exact energy testing identity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace

namespace JSPPenrose

private theorem lp_tendsto_of_dominated_square
    {X : Type*} [MeasurableSpace X] {measure : Measure X}
    (sequence : ℕ → Lp ℝ 2 measure) (target weight : Lp ℝ 2 measure)
    (hbound : ∀ index, ∀ᵐ point ∂measure,
      |sequence index point - target point| ≤ 2 * |weight point|)
    (hpointwise : ∀ᵐ point ∂measure,
      Tendsto (fun index => sequence index point) atTop (𝓝 (target point))) :
    Tendsto sequence atTop (𝓝 target) := by
  have hintegrable : Integrable (fun point => 4 * weight point ^ 2) measure :=
    (Lp.memLp weight).integrable_sq.const_mul 4
  have hintegral : Tendsto
      (fun index => ∫ point, (sequence index point - target point) ^ 2 ∂measure)
      atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (F := fun (index : ℕ) (point : X) => (sequence index point - target point) ^ 2)
      (f := fun _ : X => (0 : ℝ))
      (fun point => 4 * weight point ^ 2)
      (fun index => ((Lp.memLp (sequence index)).aestronglyMeasurable.sub
        (Lp.memLp target).aestronglyMeasurable).pow 2) hintegrable
      (fun index => (hbound index).mono fun point hpoint => by
        have hsquare := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2 * |weight point|)).mpr hpoint
        simp only [sq_abs, mul_pow] at hsquare
        have htwo : (2 : ℝ) ^ 2 = 4 := by norm_num
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        simpa only [htwo] using hsquare)
      (hpointwise.mono fun point hpoint => by
        have hconstant : Tendsto (fun _ : ℕ => target point) atTop (𝓝 (target point)) :=
          tendsto_const_nhds
        simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
          (hpoint.sub hconstant).pow 2)
    simpa only [integral_zero] using h
  have hidentity (index : ℕ) : ‖sequence index - target‖ ^ 2 =
      ∫ point, (sequence index point - target point) ^ 2 ∂measure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (sequence index) target] with point hpoint
    rw [Real.inner_apply, hpoint, Pi.sub_apply]
    ring
  have hnormSquare : Tendsto (fun index => ‖sequence index - target‖ ^ 2) atTop (𝓝 0) := by
    simpa only [hidentity] using hintegral
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hroot := (Real.continuous_sqrt.tendsto 0).comp hnormSquare
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hroot

namespace ManifoldMixedGraph.IntrinsicH1

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicPositivePartMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicPositivePartBorelSpace : BorelSpace M := ⟨rfl⟩

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))

private theorem norm_le_value_gradient_sum (function : IntrinsicH1 data domain hcompact) :
    ‖function‖ ≤ ‖valueMap data hcompact function‖ + ‖gradientMagnitude data hcompact function‖ := by
  have hidentity := gradientMagnitude_norm_sq data hcompact function
  rw [dirichletForm_self] at hidentity
  have hnonnegative := mul_nonneg (norm_nonneg (valueMap data hcompact function))
    (norm_nonneg (gradientMagnitude data hcompact function))
  nlinarith [norm_nonneg function, norm_nonneg (valueMap data hcompact function),
    norm_nonneg (gradientMagnitude data hcompact function)]

private theorem approximation_abs_le (level width : ℝ) (hlevel : 0 ≤ level) (hwidth : 0 < width)
    (value : ℝ) : |SmoothPositivePartApproximation.approximation level width value| ≤ |value| := by
  rw [abs_of_nonneg (SmoothPositivePartApproximation.approximation_nonneg hwidth value)]
  apply (SmoothPositivePartApproximation.approximation_le_positivePart hwidth value).trans
  exact max_le ((sub_le_self value hlevel).trans (le_abs_self value)) (abs_nonneg value)

private def approximationWidth (index : ℕ) : ℝ := 1 / ((index : ℝ) + 1)

private theorem approximationWidth_pos (index : ℕ) : 0 < approximationWidth index := by
  dsimp only [approximationWidth]
  positivity

def smoothPositivePartSequence (level : ℝ) (hlevel : 0 ≤ level)
    (function : IntrinsicH1 data domain hcompact) (index : ℕ) : IntrinsicH1 data domain hcompact :=
  smoothComposition data hcompact
    (SmoothPositivePartApproximation.approximation level (1 / ((index : ℝ) + 1)))
    (SmoothPositivePartApproximation.approximation_contDiff level (1 / ((index : ℝ) + 1)))
    (SmoothPositivePartApproximation.approximation_zero hlevel
      (by positivity : 0 < 1 / ((index : ℝ) + 1))) function

private theorem approximation_deriv_abs_le (level : ℝ) (index : ℕ) (value : ℝ) :
    |deriv (SmoothPositivePartApproximation.approximation level (approximationWidth index)) value| ≤ 1 := by
  obtain ⟨hpositive, hbound⟩ :=
    SmoothPositivePartApproximation.approximation_deriv_bounds level (approximationWidth index) value
  rwa [abs_of_nonneg hpositive]

private theorem positivePart_memLp (level : ℝ) (hlevel : 0 ≤ level)
    (function : IntrinsicH1 data domain hcompact) :
    MemLp (fun point => max (valueMap data hcompact function point - level) 0) 2 data.volume := by
  apply (Lp.memLp (valueMap data hcompact function)).of_le
  · have hcontinuous : Continuous (fun value : ℝ => max (value - level) 0) :=
      (continuous_id.sub continuous_const).max continuous_const
    exact hcontinuous.comp_aestronglyMeasurable (Lp.memLp (valueMap data hcompact function)).aestronglyMeasurable
  · exact Eventually.of_forall fun point => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le ((sub_le_self _ hlevel).trans (le_abs_self _)) (abs_nonneg _)

private def positivePartValue (level : ℝ) (hlevel : 0 ≤ level)
    (function : IntrinsicH1 data domain hcompact) : Lp ℝ 2 data.volume :=
  (positivePart_memLp data hcompact level hlevel function).toLp
    (fun point => max (valueMap data hcompact function point - level) 0)

private theorem positivePartGradient_memLp (level : ℝ) (function : IntrinsicH1 data domain hcompact) :
    MemLp ({point | level < valueMap data hcompact function point}.indicator
      (gradientMagnitude data hcompact function : M → ℝ)) 2 data.volume :=
  MemLp.indicator
    (measurableSet_lt measurable_const (Lp.stronglyMeasurable (valueMap data hcompact function)).measurable).nullMeasurableSet
    (Lp.memLp (gradientMagnitude data hcompact function))

private def positivePartGradient (level : ℝ) (function : IntrinsicH1 data domain hcompact) :
    Lp ℝ 2 data.volume :=
  (positivePartGradient_memLp data hcompact level function).toLp
    ({point | level < valueMap data hcompact function point}.indicator
      (gradientMagnitude data hcompact function : M → ℝ))

private theorem positivePartValue_ae (level : ℝ) (hlevel : 0 ≤ level)
    (function : IntrinsicH1 data domain hcompact) :
    (positivePartValue data hcompact level hlevel function : M → ℝ) =ᵐ[data.volume]
      fun point => max (valueMap data hcompact function point - level) 0 :=
  (positivePart_memLp data hcompact level hlevel function).coeFn_toLp

private theorem positivePartGradient_ae (level : ℝ) (function : IntrinsicH1 data domain hcompact) :
    (positivePartGradient data hcompact level function : M → ℝ) =ᵐ[data.volume]
      fun point => if level < valueMap data hcompact function point then
        gradientMagnitude data hcompact function point else 0 := by
  have h := (positivePartGradient_memLp data hcompact level function).coeFn_toLp
  filter_upwards [h] with point hpoint
  simpa only [positivePartGradient, Set.indicator_apply, mem_setOf_eq] using hpoint

private theorem smoothPositivePart_value_ae (level : ℝ) (hlevel : 0 ≤ level)
    (function : IntrinsicH1 data domain hcompact) (index : ℕ) :
    (valueMap data hcompact (smoothPositivePartSequence data hcompact level hlevel function index) : M → ℝ)
      =ᵐ[data.volume] fun point =>
        SmoothPositivePartApproximation.approximation level (approximationWidth index)
          (valueMap data hcompact function point) :=
  smoothComposition_value_ae data hcompact
    (SmoothPositivePartApproximation.approximation level (approximationWidth index))
    (SmoothPositivePartApproximation.approximation_contDiff level (approximationWidth index))
    (SmoothPositivePartApproximation.approximation_zero hlevel (approximationWidth_pos index))
    1 (by norm_num) (approximation_deriv_abs_le level index) function

private theorem smoothPositivePart_gradient_ae (level : ℝ) (hlevel : 0 ≤ level)
    (function : IntrinsicH1 data domain hcompact) (index : ℕ) :
    (gradientMagnitude data hcompact (smoothPositivePartSequence data hcompact level hlevel function index) : M → ℝ)
      =ᵐ[data.volume] fun point =>
        deriv (SmoothPositivePartApproximation.approximation level (approximationWidth index))
          (valueMap data hcompact function point) * gradientMagnitude data hcompact function point := by
  have h := gradientMagnitude_smoothComposition_ae data hcompact
    (SmoothPositivePartApproximation.approximation level (approximationWidth index))
    (SmoothPositivePartApproximation.approximation_contDiff level (approximationWidth index))
    (SmoothPositivePartApproximation.approximation_zero hlevel (approximationWidth_pos index))
    1 (by norm_num) (approximation_deriv_abs_le level index) function
  filter_upwards [h] with point hpoint
  change gradientMagnitude data hcompact
    (smoothPositivePartSequence data hcompact level hlevel function index) point = _ at hpoint
  rw [hpoint, abs_of_nonneg
    (SmoothPositivePartApproximation.approximation_deriv_bounds level (approximationWidth index) _).1]

private theorem smoothPositivePart_value_tendsto (level : ℝ) (hlevel : 0 ≤ level)
    (function : IntrinsicH1 data domain hcompact) :
    Tendsto (fun index => valueMap data hcompact
      (smoothPositivePartSequence data hcompact level hlevel function index)) atTop
      (𝓝 (positivePartValue data hcompact level hlevel function)) := by
  apply lp_tendsto_of_dominated_square _ _ (valueMap data hcompact function)
  · intro index
    filter_upwards [smoothPositivePart_value_ae data hcompact level hlevel function index,
      positivePartValue_ae data hcompact level hlevel function] with point hsequence htarget
    rw [hsequence, htarget]
    have hfirst := approximation_abs_le level (approximationWidth index) hlevel
      (approximationWidth_pos index) (valueMap data hcompact function point)
    have hsecond : |max (valueMap data hcompact function point - level) 0| ≤
        |valueMap data hcompact function point| := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((sub_le_self _ hlevel).trans (le_abs_self _)) (abs_nonneg _)
    exact (abs_sub _ _).trans ((add_le_add hfirst hsecond).trans_eq (two_mul _).symm)
  · filter_upwards [ae_all_iff.mpr (smoothPositivePart_value_ae data hcompact level hlevel function),
      positivePartValue_ae data hcompact level hlevel function] with point hsequence htarget
    simpa only [hsequence, htarget, approximationWidth] using
      SmoothPositivePartApproximation.approximation_tendsto_positivePart level
        (valueMap data hcompact function point)

private theorem smoothPositivePart_gradient_tendsto (level : ℝ) (hlevel : 0 ≤ level)
    (function : IntrinsicH1 data domain hcompact) :
    Tendsto (fun index => gradientMagnitude data hcompact
      (smoothPositivePartSequence data hcompact level hlevel function index)) atTop
      (𝓝 (positivePartGradient data hcompact level function)) := by
  apply lp_tendsto_of_dominated_square _ _ (gradientMagnitude data hcompact function)
  · intro index
    filter_upwards [smoothPositivePart_gradient_ae data hcompact level hlevel function index,
      positivePartGradient_ae data hcompact level function,
      gradientMagnitude_nonneg data hcompact function] with point hsequence htarget hpositive
    rw [hsequence, htarget]
    have hslope := SmoothPositivePartApproximation.approximation_deriv_bounds
      level (approximationWidth index) (valueMap data hcompact function point)
    have hfirst : |deriv (SmoothPositivePartApproximation.approximation level (approximationWidth index))
        (valueMap data hcompact function point) * gradientMagnitude data hcompact function point| ≤
        |gradientMagnitude data hcompact function point| := by
      rw [abs_mul, abs_of_nonneg hslope.1]
      exact (mul_le_mul_of_nonneg_right hslope.2 (abs_nonneg _)).trans_eq (one_mul _)
    have hsecond : |if level < valueMap data hcompact function point then
        gradientMagnitude data hcompact function point else 0| ≤
        |gradientMagnitude data hcompact function point| := by split_ifs <;> simp
    exact (abs_sub _ _).trans ((add_le_add hfirst hsecond).trans_eq (two_mul _).symm)
  · filter_upwards [ae_all_iff.mpr (smoothPositivePart_gradient_ae data hcompact level hlevel function),
      positivePartGradient_ae data hcompact level function] with point hsequence htarget
    have h := (SmoothPositivePartApproximation.approximation_deriv_tendsto_indicator level
      (valueMap data hcompact function point)).mul_const (gradientMagnitude data hcompact function point)
    simpa only [hsequence, htarget, approximationWidth, ite_mul, one_mul, zero_mul] using h

private theorem smoothPositivePart_difference_gradient_norm (level : ℝ) (hlevel : 0 ≤ level)
    (function : IntrinsicH1 data domain hcompact) (first second : ℕ) :
    ‖gradientMagnitude data hcompact
      (smoothPositivePartSequence data hcompact level hlevel function first -
        smoothPositivePartSequence data hcompact level hlevel function second)‖ =
      ‖gradientMagnitude data hcompact (smoothPositivePartSequence data hcompact level hlevel function first) -
        gradientMagnitude data hcompact (smoothPositivePartSequence data hcompact level hlevel function second)‖ := by
  have hclass : gradientMagnitude data hcompact
      (smoothPositivePartSequence data hcompact level hlevel function first -
        smoothPositivePartSequence data hcompact level hlevel function second) =
      |gradientMagnitude data hcompact (smoothPositivePartSequence data hcompact level hlevel function first) -
        gradientMagnitude data hcompact (smoothPositivePartSequence data hcompact level hlevel function second)| := by
    apply Lp.ext
    filter_upwards [gradientMagnitude_smoothComposition_sub_ae data hcompact
      (SmoothPositivePartApproximation.approximation level (approximationWidth first))
      (SmoothPositivePartApproximation.approximation level (approximationWidth second))
      (SmoothPositivePartApproximation.approximation_contDiff level (approximationWidth first))
      (SmoothPositivePartApproximation.approximation_contDiff level (approximationWidth second))
      (SmoothPositivePartApproximation.approximation_zero hlevel (approximationWidth_pos first))
      (SmoothPositivePartApproximation.approximation_zero hlevel (approximationWidth_pos second))
      1 1 (by norm_num) (by norm_num)
      (approximation_deriv_abs_le level first) (approximation_deriv_abs_le level second) function,
      smoothPositivePart_gradient_ae data hcompact level hlevel function first,
      smoothPositivePart_gradient_ae data hcompact level hlevel function second,
      gradientMagnitude_nonneg data hcompact function,
      Lp.coeFn_abs (gradientMagnitude data hcompact
        (smoothPositivePartSequence data hcompact level hlevel function first) -
          gradientMagnitude data hcompact (smoothPositivePartSequence data hcompact level hlevel function second)),
      Lp.coeFn_sub
        (gradientMagnitude data hcompact (smoothPositivePartSequence data hcompact level hlevel function first))
        (gradientMagnitude data hcompact (smoothPositivePartSequence data hcompact level hlevel function second))]
      with point hchain hfirst hsecond hpositive habs hsub
    change gradientMagnitude data hcompact
      (smoothPositivePartSequence data hcompact level hlevel function first -
        smoothPositivePartSequence data hcompact level hlevel function second) point = _ at hchain
    rw [hchain, habs, hsub, Pi.sub_apply, hfirst, hsecond, ← sub_mul, abs_mul, abs_of_nonneg hpositive]
  rw [hclass, norm_abs_eq_norm]

theorem smoothPositivePartSequence_cauchy (level : ℝ) (hlevel : 0 ≤ level)
    (function : IntrinsicH1 data domain hcompact) :
    CauchySeq (smoothPositivePartSequence data hcompact level hlevel function) := by
  have hvalue := smoothPositivePart_value_tendsto data hcompact level hlevel function
  have hgradient := smoothPositivePart_gradient_tendsto data hcompact level hlevel function
  have hcauchyValue := (Metric.cauchySeq_iff.mp hvalue.cauchySeq)
  have hcauchyGradient := (Metric.cauchySeq_iff.mp hgradient.cauchySeq)
  apply Metric.cauchySeq_iff.mpr
  intro epsilon hepsilon
  obtain ⟨firstIndex, hfirst⟩ := hcauchyValue (epsilon / 2) (half_pos hepsilon)
  obtain ⟨secondIndex, hsecond⟩ := hcauchyGradient (epsilon / 2) (half_pos hepsilon)
  refine ⟨max firstIndex secondIndex, ?_⟩
  intro first hfirstIndex second hsecondIndex
  have hv := hfirst first ((le_max_left _ _).trans hfirstIndex)
    second ((le_max_left _ _).trans hsecondIndex)
  have hg := hsecond first ((le_max_right _ _).trans hfirstIndex)
    second ((le_max_right _ _).trans hsecondIndex)
  rw [dist_eq_norm] at hv hg ⊢
  have hbound := norm_le_value_gradient_sum data hcompact
    (smoothPositivePartSequence data hcompact level hlevel function first -
      smoothPositivePartSequence data hcompact level hlevel function second)
  rw [map_sub, smoothPositivePart_difference_gradient_norm data hcompact level hlevel function] at hbound
  linarith

theorem exists_positivePart (level : ℝ) (hlevel : 0 ≤ level)
    (function : IntrinsicH1 data domain hcompact) :
    ∃ truncation : IntrinsicH1 data domain hcompact,
      Tendsto (smoothPositivePartSequence data hcompact level hlevel function) atTop (𝓝 truncation) ∧
      (valueMap data hcompact truncation : M → ℝ) =ᵐ[data.volume]
        (fun point => max (valueMap data hcompact function point - level) 0) ∧
      (gradientMagnitude data hcompact truncation : M → ℝ) =ᵐ[data.volume]
        (fun point => if level < valueMap data hcompact function point then
          gradientMagnitude data hcompact function point else 0) := by
  obtain ⟨truncation, htendsto⟩ := cauchySeq_tendsto_of_complete
    (smoothPositivePartSequence_cauchy data hcompact level hlevel function)
  have hvalue : valueMap data hcompact truncation = positivePartValue data hcompact level hlevel function :=
    tendsto_nhds_unique ((valueMap data hcompact).continuous.tendsto truncation |>.comp htendsto)
      (smoothPositivePart_value_tendsto data hcompact level hlevel function)
  have hgradient : gradientMagnitude data hcompact truncation = positivePartGradient data hcompact level function :=
    tendsto_nhds_unique ((gradientMagnitude_continuous data hcompact).tendsto truncation |>.comp htendsto)
      (smoothPositivePart_gradient_tendsto data hcompact level hlevel function)
  refine ⟨truncation, htendsto, ?_, ?_⟩
  · rw [hvalue]
    exact positivePartValue_ae data hcompact level hlevel function
  · rw [hgradient]
    exact positivePartGradient_ae data hcompact level function

theorem exists_positivePart_with_energy (level : ℝ) (hlevel : 0 ≤ level)
    (function : IntrinsicH1 data domain hcompact) :
    ∃ truncation : IntrinsicH1 data domain hcompact,
      (valueMap data hcompact truncation : M → ℝ) =ᵐ[data.volume]
        (fun point => max (valueMap data hcompact function point - level) 0) ∧
      (gradientMagnitude data hcompact truncation : M → ℝ) =ᵐ[data.volume]
        (fun point => if level < valueMap data hcompact function point then
          gradientMagnitude data hcompact function point else 0) ∧
      dirichletForm data hcompact function truncation =
        dirichletForm data hcompact truncation truncation := by
  obtain ⟨truncation, htendsto, hvalue, hgradient⟩ :=
    exists_positivePart data hcompact level hlevel function
  refine ⟨truncation, hvalue, hgradient, ?_⟩
  have hformLimit : Tendsto (fun index => dirichletForm data hcompact function
      (smoothPositivePartSequence data hcompact level hlevel function index)) atTop
      (𝓝 (dirichletForm data hcompact function truncation)) :=
    ((dirichletForm data hcompact function).continuous.tendsto truncation).comp htendsto
  have henergyLimit : Tendsto (fun index => ∫ point,
      deriv (SmoothPositivePartApproximation.approximation level (approximationWidth index))
        (valueMap data hcompact function point) * gradientMagnitude data hcompact function point ^ 2
        ∂data.volume) atTop
      (𝓝 (∫ point, if level < valueMap data hcompact function point then
        gradientMagnitude data hcompact function point ^ 2 else 0 ∂data.volume)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun point => gradientMagnitude data hcompact function point ^ 2)
    · intro index
      exact (((SmoothPositivePartApproximation.approximation_contDiff level (approximationWidth index)).continuous_deriv
        (by simp)).comp_aestronglyMeasurable
          (Lp.memLp (valueMap data hcompact function)).aestronglyMeasurable).mul
            ((Lp.memLp (gradientMagnitude data hcompact function)).aestronglyMeasurable.pow 2)
    · exact (Lp.memLp (gradientMagnitude data hcompact function)).integrable_sq
    · intro index
      exact Eventually.of_forall fun point => by
        have hslope := SmoothPositivePartApproximation.approximation_deriv_bounds
          level (approximationWidth index) (valueMap data hcompact function point)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hslope.1,
          abs_of_nonneg (sq_nonneg _)]
        exact (mul_le_mul_of_nonneg_right hslope.2 (sq_nonneg _)).trans_eq (one_mul _)
    · exact Eventually.of_forall fun point => by
        have h := (SmoothPositivePartApproximation.approximation_deriv_tendsto_indicator level
          (valueMap data hcompact function point)).mul_const
            (gradientMagnitude data hcompact function point ^ 2)
        simpa only [approximationWidth, ite_mul, one_mul, zero_mul] using h
  have hformIntegral : dirichletForm data hcompact function truncation =
      ∫ point, if level < valueMap data hcompact function point then
        gradientMagnitude data hcompact function point ^ 2 else 0 ∂data.volume := by
    apply tendsto_nhds_unique hformLimit
    have hequal (index : ℕ) := dirichletForm_smoothComposition_eq_integral data hcompact
      (SmoothPositivePartApproximation.approximation level (approximationWidth index))
      (SmoothPositivePartApproximation.approximation_contDiff level (approximationWidth index))
      (SmoothPositivePartApproximation.approximation_zero hlevel (approximationWidth_pos index))
      1 (by norm_num) (approximation_deriv_abs_le level index) function
    have hformEquals (index : ℕ) :
        dirichletForm data hcompact function
          (smoothPositivePartSequence data hcompact level hlevel function index) =
        ∫ point, deriv (SmoothPositivePartApproximation.approximation level (approximationWidth index))
          (valueMap data hcompact function point) * gradientMagnitude data hcompact function point ^ 2
          ∂data.volume := hequal index
    simpa only [hformEquals] using henergyLimit
  have hnormIntegral : (∫ point, if level < valueMap data hcompact function point then
      gradientMagnitude data hcompact function point ^ 2 else 0 ∂data.volume) =
      ‖gradientMagnitude data hcompact truncation‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hgradient] with point hpoint
    rw [Real.inner_apply, hpoint]
    split_ifs <;> ring
  rw [hformIntegral, hnormIntegral, gradientMagnitude_norm_sq]

def positivePart (level : ℝ) (hlevel : 0 ≤ level)
    (function : IntrinsicH1 data domain hcompact) : IntrinsicH1 data domain hcompact :=
  Classical.choose (exists_positivePart_with_energy data hcompact level hlevel function)

theorem positivePart_value_ae (level : ℝ) (hlevel : 0 ≤ level)
    (function : IntrinsicH1 data domain hcompact) :
    (valueMap data hcompact (positivePart data hcompact level hlevel function) : M → ℝ)
      =ᵐ[data.volume] fun point => max (valueMap data hcompact function point - level) 0 :=
  (Classical.choose_spec (exists_positivePart_with_energy data hcompact level hlevel function)).1

theorem positivePart_gradient_ae (level : ℝ) (hlevel : 0 ≤ level)
    (function : IntrinsicH1 data domain hcompact) :
    (gradientMagnitude data hcompact (positivePart data hcompact level hlevel function) : M → ℝ)
      =ᵐ[data.volume] fun point => if level < valueMap data hcompact function point then
        gradientMagnitude data hcompact function point else 0 :=
  (Classical.choose_spec (exists_positivePart_with_energy data hcompact level hlevel function)).2.1

theorem dirichletForm_positivePart (level : ℝ) (hlevel : 0 ≤ level)
    (function : IntrinsicH1 data domain hcompact) :
    dirichletForm data hcompact function (positivePart data hcompact level hlevel function) =
      dirichletForm data hcompact (positivePart data hcompact level hlevel function)
        (positivePart data hcompact level hlevel function) :=
  (Classical.choose_spec (exists_positivePart_with_energy data hcompact level hlevel function)).2.2

end ManifoldMixedGraph.IntrinsicH1

end JSPPenrose
