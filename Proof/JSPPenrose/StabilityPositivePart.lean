import JSPPenrose.StabilityCompositionPairing
import JSPPenrose.SmoothPositivePartApproximation

/-!
Positive-part truncation of actual surface H1 elements, constructed by
smooth scalar approximation with exact limiting energy testing.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace

namespace JSPPenrose.SurfaceEnergy

theorem lp_tendsto_of_dominated_square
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

namespace H1

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance stabilityPositivePartInstance0 : MeasurableSpace M := borel M
local instance stabilityPositivePartInstance1 : BorelSpace M := ⟨rfl⟩
local instance stabilityPositivePartInstance2 : MeasurableSpace S := borel S
local instance stabilityPositivePartInstance3 : BorelSpace S := ⟨rfl⟩

variable (surface : EmbeddedSurface M S) (data : SmoothInitialData M)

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
    (function : H1 surface data) (index : ℕ) : H1 surface data :=
  smoothComposition surface data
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
    (function : H1 surface data) :
    MemLp (fun point => max (valueMap surface data function point - level) 0) 2
      (surface.inducedAreaMeasure data) := by
  apply (Lp.memLp (valueMap surface data function)).of_le
  · have hcontinuous : Continuous (fun value : ℝ => max (value - level) 0) :=
      (continuous_id.sub continuous_const).max continuous_const
    exact hcontinuous.comp_aestronglyMeasurable (Lp.memLp (valueMap surface data function)).aestronglyMeasurable
  · exact Eventually.of_forall fun point => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le ((sub_le_self _ hlevel).trans (le_abs_self _)) (abs_nonneg _)

private def positivePartValue (level : ℝ) (hlevel : 0 ≤ level)
    (function : H1 surface data) : Lp ℝ 2 (surface.inducedAreaMeasure data) :=
  (positivePart_memLp surface data level hlevel function).toLp
    (fun point => max (valueMap surface data function point - level) 0)

private theorem positivePartGradient_memLp (level : ℝ) (function : H1 surface data) :
    MemLp ({point | level < valueMap surface data function point}.indicator
      (gradientMagnitude surface data function : S → ℝ)) 2 (surface.inducedAreaMeasure data) :=
  MemLp.indicator
    (measurableSet_lt measurable_const (Lp.stronglyMeasurable (valueMap surface data function)).measurable).nullMeasurableSet
    (Lp.memLp (gradientMagnitude surface data function))

private def positivePartGradient (level : ℝ) (function : H1 surface data) :
    Lp ℝ 2 (surface.inducedAreaMeasure data) :=
  (positivePartGradient_memLp surface data level function).toLp
    ({point | level < valueMap surface data function point}.indicator
      (gradientMagnitude surface data function : S → ℝ))

private theorem positivePartValue_ae (level : ℝ) (hlevel : 0 ≤ level)
    (function : H1 surface data) :
    (positivePartValue surface data level hlevel function : S → ℝ) =ᵐ[surface.inducedAreaMeasure data]
      fun point => max (valueMap surface data function point - level) 0 :=
  (positivePart_memLp surface data level hlevel function).coeFn_toLp

private theorem positivePartGradient_ae (level : ℝ) (function : H1 surface data) :
    (positivePartGradient surface data level function : S → ℝ) =ᵐ[surface.inducedAreaMeasure data]
      fun point => if level < valueMap surface data function point then
        gradientMagnitude surface data function point else 0 := by
  have h := (positivePartGradient_memLp surface data level function).coeFn_toLp
  filter_upwards [h] with point hpoint
  simpa only [positivePartGradient, Set.indicator_apply, mem_ofPred_eq] using hpoint

private theorem smoothPositivePart_value_ae (level : ℝ) (hlevel : 0 ≤ level)
    (function : H1 surface data) (index : ℕ) :
    (valueMap surface data (smoothPositivePartSequence surface data level hlevel function index) : S → ℝ)
      =ᵐ[surface.inducedAreaMeasure data] fun point =>
        SmoothPositivePartApproximation.approximation level (approximationWidth index)
          (valueMap surface data function point) :=
  smoothComposition_value_ae surface data
    (SmoothPositivePartApproximation.approximation level (approximationWidth index))
    (SmoothPositivePartApproximation.approximation_contDiff level (approximationWidth index))
    (SmoothPositivePartApproximation.approximation_zero hlevel (approximationWidth_pos index))
    1 (by norm_num) (approximation_deriv_abs_le level index) function

private theorem smoothPositivePart_gradient_ae (level : ℝ) (hlevel : 0 ≤ level)
    (function : H1 surface data) (index : ℕ) :
    (gradientMagnitude surface data (smoothPositivePartSequence surface data level hlevel function index) : S → ℝ)
      =ᵐ[surface.inducedAreaMeasure data] fun point =>
        deriv (SmoothPositivePartApproximation.approximation level (approximationWidth index))
          (valueMap surface data function point) * gradientMagnitude surface data function point := by
  have h := gradientMagnitude_smoothComposition_ae surface data
    (SmoothPositivePartApproximation.approximation level (approximationWidth index))
    (SmoothPositivePartApproximation.approximation_contDiff level (approximationWidth index))
    (SmoothPositivePartApproximation.approximation_zero hlevel (approximationWidth_pos index))
    1 (by norm_num) (approximation_deriv_abs_le level index) function
  filter_upwards [h] with point hpoint
  change gradientMagnitude surface data
    (smoothPositivePartSequence surface data level hlevel function index) point = _ at hpoint
  rw [hpoint, abs_of_nonneg
    (SmoothPositivePartApproximation.approximation_deriv_bounds level (approximationWidth index) _).1]

private theorem smoothPositivePart_value_tendsto (level : ℝ) (hlevel : 0 ≤ level)
    (function : H1 surface data) :
    Tendsto (fun index => valueMap surface data
      (smoothPositivePartSequence surface data level hlevel function index)) atTop
      (𝓝 (positivePartValue surface data level hlevel function)) := by
  apply lp_tendsto_of_dominated_square _ _ (valueMap surface data function)
  · intro index
    filter_upwards [smoothPositivePart_value_ae surface data level hlevel function index,
      positivePartValue_ae surface data level hlevel function] with point hsequence htarget
    rw [hsequence, htarget]
    have hfirst := approximation_abs_le level (approximationWidth index) hlevel
      (approximationWidth_pos index) (valueMap surface data function point)
    have hsecond : |max (valueMap surface data function point - level) 0| ≤
        |valueMap surface data function point| := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((sub_le_self _ hlevel).trans (le_abs_self _)) (abs_nonneg _)
    exact (abs_sub _ _).trans ((add_le_add hfirst hsecond).trans_eq (two_mul _).symm)
  · filter_upwards [ae_all_iff.mpr (smoothPositivePart_value_ae surface data level hlevel function),
      positivePartValue_ae surface data level hlevel function] with point hsequence htarget
    simpa only [hsequence, htarget, approximationWidth] using
      SmoothPositivePartApproximation.approximation_tendsto_positivePart level
        (valueMap surface data function point)

private theorem smoothPositivePart_gradient_tendsto (level : ℝ) (hlevel : 0 ≤ level)
    (function : H1 surface data) :
    Tendsto (fun index => gradientMagnitude surface data
      (smoothPositivePartSequence surface data level hlevel function index)) atTop
      (𝓝 (positivePartGradient surface data level function)) := by
  apply lp_tendsto_of_dominated_square _ _ (gradientMagnitude surface data function)
  · intro index
    filter_upwards [smoothPositivePart_gradient_ae surface data level hlevel function index,
      positivePartGradient_ae surface data level function,
      gradientMagnitude_nonneg surface data function] with point hsequence htarget hpositive
    rw [hsequence, htarget]
    have hslope := SmoothPositivePartApproximation.approximation_deriv_bounds
      level (approximationWidth index) (valueMap surface data function point)
    have hfirst : |deriv (SmoothPositivePartApproximation.approximation level (approximationWidth index))
        (valueMap surface data function point) * gradientMagnitude surface data function point| ≤
        |gradientMagnitude surface data function point| := by
      rw [abs_mul, abs_of_nonneg hslope.1]
      exact (mul_le_mul_of_nonneg_right hslope.2 (abs_nonneg _)).trans_eq (one_mul _)
    have hsecond : |if level < valueMap surface data function point then
        gradientMagnitude surface data function point else 0| ≤
        |gradientMagnitude surface data function point| := by split_ifs <;> simp
    exact (abs_sub _ _).trans ((add_le_add hfirst hsecond).trans_eq (two_mul _).symm)
  · filter_upwards [ae_all_iff.mpr (smoothPositivePart_gradient_ae surface data level hlevel function),
      positivePartGradient_ae surface data level function] with point hsequence htarget
    have h := (SmoothPositivePartApproximation.approximation_deriv_tendsto_indicator level
      (valueMap surface data function point)).mul_const (gradientMagnitude surface data function point)
    simpa only [hsequence, htarget, approximationWidth, ite_mul, one_mul, zero_mul] using h

private theorem smoothPositivePart_difference_gradient_norm (level : ℝ) (hlevel : 0 ≤ level)
    (function : H1 surface data) (first second : ℕ) :
    ‖gradientMagnitude surface data
      (smoothPositivePartSequence surface data level hlevel function first -
        smoothPositivePartSequence surface data level hlevel function second)‖ =
      ‖gradientMagnitude surface data (smoothPositivePartSequence surface data level hlevel function first) -
        gradientMagnitude surface data (smoothPositivePartSequence surface data level hlevel function second)‖ := by
  have hclass : gradientMagnitude surface data
      (smoothPositivePartSequence surface data level hlevel function first -
        smoothPositivePartSequence surface data level hlevel function second) =
      |gradientMagnitude surface data (smoothPositivePartSequence surface data level hlevel function first) -
        gradientMagnitude surface data (smoothPositivePartSequence surface data level hlevel function second)| := by
    apply Lp.ext
    filter_upwards [gradientMagnitude_smoothComposition_sub_ae surface data
      (SmoothPositivePartApproximation.approximation level (approximationWidth first))
      (SmoothPositivePartApproximation.approximation level (approximationWidth second))
      (SmoothPositivePartApproximation.approximation_contDiff level (approximationWidth first))
      (SmoothPositivePartApproximation.approximation_contDiff level (approximationWidth second))
      (SmoothPositivePartApproximation.approximation_zero hlevel (approximationWidth_pos first))
      (SmoothPositivePartApproximation.approximation_zero hlevel (approximationWidth_pos second))
      1 1 (by norm_num) (by norm_num)
      (approximation_deriv_abs_le level first) (approximation_deriv_abs_le level second) function,
      smoothPositivePart_gradient_ae surface data level hlevel function first,
      smoothPositivePart_gradient_ae surface data level hlevel function second,
      gradientMagnitude_nonneg surface data function,
      Lp.coeFn_abs (gradientMagnitude surface data
        (smoothPositivePartSequence surface data level hlevel function first) -
          gradientMagnitude surface data (smoothPositivePartSequence surface data level hlevel function second)),
      Lp.coeFn_sub
        (gradientMagnitude surface data (smoothPositivePartSequence surface data level hlevel function first))
        (gradientMagnitude surface data (smoothPositivePartSequence surface data level hlevel function second))]
      with point hchain hfirst hsecond hpositive habs hsub
    change gradientMagnitude surface data
      (smoothPositivePartSequence surface data level hlevel function first -
        smoothPositivePartSequence surface data level hlevel function second) point = _ at hchain
    rw [hchain, habs, hsub, Pi.sub_apply, hfirst, hsecond, ← sub_mul, abs_mul, abs_of_nonneg hpositive]
  rw [hclass, norm_abs_eq_norm]

theorem smoothPositivePartSequence_cauchy (level : ℝ) (hlevel : 0 ≤ level)
    (function : H1 surface data) :
    CauchySeq (smoothPositivePartSequence surface data level hlevel function) := by
  have hvalue := smoothPositivePart_value_tendsto surface data level hlevel function
  have hgradient := smoothPositivePart_gradient_tendsto surface data level hlevel function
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
  have hbound := norm_le_value_gradient_sum surface data
    (smoothPositivePartSequence surface data level hlevel function first -
      smoothPositivePartSequence surface data level hlevel function second)
  rw [map_sub, smoothPositivePart_difference_gradient_norm surface data level hlevel function] at hbound
  linarith

theorem exists_positivePart (level : ℝ) (hlevel : 0 ≤ level)
    (function : H1 surface data) :
    ∃ truncation : H1 surface data,
      Tendsto (smoothPositivePartSequence surface data level hlevel function) atTop (𝓝 truncation) ∧
      (valueMap surface data truncation : S → ℝ) =ᵐ[surface.inducedAreaMeasure data]
        (fun point => max (valueMap surface data function point - level) 0) ∧
      (gradientMagnitude surface data truncation : S → ℝ) =ᵐ[surface.inducedAreaMeasure data]
        (fun point => if level < valueMap surface data function point then
          gradientMagnitude surface data function point else 0) := by
  obtain ⟨truncation, htendsto⟩ := cauchySeq_tendsto_of_complete
    (smoothPositivePartSequence_cauchy surface data level hlevel function)
  have hvalue : valueMap surface data truncation = positivePartValue surface data level hlevel function :=
    tendsto_nhds_unique ((valueMap surface data).continuous.tendsto truncation |>.comp htendsto)
      (smoothPositivePart_value_tendsto surface data level hlevel function)
  have hgradient : gradientMagnitude surface data truncation = positivePartGradient surface data level function :=
    tendsto_nhds_unique ((gradientMagnitude_continuous surface data).tendsto truncation |>.comp htendsto)
      (smoothPositivePart_gradient_tendsto surface data level hlevel function)
  refine ⟨truncation, htendsto, ?_, ?_⟩
  · rw [hvalue]
    exact positivePartValue_ae surface data level hlevel function
  · rw [hgradient]
    exact positivePartGradient_ae surface data level function

theorem exists_positivePart_with_energy (level : ℝ) (hlevel : 0 ≤ level)
    (function : H1 surface data) :
    ∃ truncation : H1 surface data,
      (valueMap surface data truncation : S → ℝ) =ᵐ[surface.inducedAreaMeasure data]
        (fun point => max (valueMap surface data function point - level) 0) ∧
      (gradientMagnitude surface data truncation : S → ℝ) =ᵐ[surface.inducedAreaMeasure data]
        (fun point => if level < valueMap surface data function point then
          gradientMagnitude surface data function point else 0) ∧
      dirichletForm surface data function truncation =
        dirichletForm surface data truncation truncation := by
  obtain ⟨truncation, htendsto, hvalue, hgradient⟩ :=
    exists_positivePart surface data level hlevel function
  refine ⟨truncation, hvalue, hgradient, ?_⟩
  have hformLimit : Tendsto (fun index => dirichletForm surface data function
      (smoothPositivePartSequence surface data level hlevel function index)) atTop
      (𝓝 (dirichletForm surface data function truncation)) :=
    ((dirichletForm surface data function).continuous.tendsto truncation).comp htendsto
  have henergyLimit : Tendsto (fun index => ∫ point,
      deriv (SmoothPositivePartApproximation.approximation level (approximationWidth index))
        (valueMap surface data function point) * gradientMagnitude surface data function point ^ 2
        ∂surface.inducedAreaMeasure data) atTop
      (𝓝 (∫ point, if level < valueMap surface data function point then
        gradientMagnitude surface data function point ^ 2 else 0 ∂surface.inducedAreaMeasure data)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun point => gradientMagnitude surface data function point ^ 2)
    · intro index
      exact (((SmoothPositivePartApproximation.approximation_contDiff level (approximationWidth index)).continuous_deriv
        (by simp)).comp_aestronglyMeasurable
          (Lp.memLp (valueMap surface data function)).aestronglyMeasurable).mul
            ((Lp.memLp (gradientMagnitude surface data function)).aestronglyMeasurable.pow 2)
    · exact (Lp.memLp (gradientMagnitude surface data function)).integrable_sq
    · intro index
      exact Eventually.of_forall fun point => by
        have hslope := SmoothPositivePartApproximation.approximation_deriv_bounds
          level (approximationWidth index) (valueMap surface data function point)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hslope.1,
          abs_of_nonneg (sq_nonneg _)]
        exact (mul_le_mul_of_nonneg_right hslope.2 (sq_nonneg _)).trans_eq (one_mul _)
    · exact Eventually.of_forall fun point => by
        have h := (SmoothPositivePartApproximation.approximation_deriv_tendsto_indicator level
          (valueMap surface data function point)).mul_const
            (gradientMagnitude surface data function point ^ 2)
        simpa only [approximationWidth, ite_mul, one_mul, zero_mul] using h
  have hformIntegral : dirichletForm surface data function truncation =
      ∫ point, if level < valueMap surface data function point then
        gradientMagnitude surface data function point ^ 2 else 0 ∂surface.inducedAreaMeasure data := by
    apply tendsto_nhds_unique hformLimit
    have hequal (index : ℕ) := dirichletForm_smoothComposition_eq_integral surface data
      (SmoothPositivePartApproximation.approximation level (approximationWidth index))
      (SmoothPositivePartApproximation.approximation_contDiff level (approximationWidth index))
      (SmoothPositivePartApproximation.approximation_zero hlevel (approximationWidth_pos index))
      1 (by norm_num) (approximation_deriv_abs_le level index) function
    have hformEquals (index : ℕ) :
        dirichletForm surface data function
          (smoothPositivePartSequence surface data level hlevel function index) =
        ∫ point, deriv (SmoothPositivePartApproximation.approximation level (approximationWidth index))
          (valueMap surface data function point) * gradientMagnitude surface data function point ^ 2
          ∂surface.inducedAreaMeasure data := hequal index
    simpa only [hformEquals] using henergyLimit
  have hnormIntegral : (∫ point, if level < valueMap surface data function point then
      gradientMagnitude surface data function point ^ 2 else 0 ∂surface.inducedAreaMeasure data) =
      ‖gradientMagnitude surface data truncation‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hgradient] with point hpoint
    rw [Real.inner_apply, hpoint]
    split_ifs <;> ring
  rw [hformIntegral, hnormIntegral, gradientMagnitude_norm_sq]

def positivePart (level : ℝ) (hlevel : 0 ≤ level)
    (function : H1 surface data) : H1 surface data :=
  Classical.choose (exists_positivePart_with_energy surface data level hlevel function)

theorem positivePart_value_ae (level : ℝ) (hlevel : 0 ≤ level)
    (function : H1 surface data) :
    (valueMap surface data (positivePart surface data level hlevel function) : S → ℝ)
      =ᵐ[surface.inducedAreaMeasure data] fun point => max (valueMap surface data function point - level) 0 :=
  (Classical.choose_spec (exists_positivePart_with_energy surface data level hlevel function)).1

theorem positivePart_gradient_ae (level : ℝ) (hlevel : 0 ≤ level)
    (function : H1 surface data) :
    (gradientMagnitude surface data (positivePart surface data level hlevel function) : S → ℝ)
      =ᵐ[surface.inducedAreaMeasure data] fun point => if level < valueMap surface data function point then
        gradientMagnitude surface data function point else 0 :=
  (Classical.choose_spec (exists_positivePart_with_energy surface data level hlevel function)).2.1

theorem dirichletForm_positivePart (level : ℝ) (hlevel : 0 ≤ level)
    (function : H1 surface data) :
    dirichletForm surface data function (positivePart surface data level hlevel function) =
      dirichletForm surface data (positivePart surface data level hlevel function)
        (positivePart surface data level hlevel function) :=
  (Classical.choose_spec (exists_positivePart_with_energy surface data level hlevel function)).2.2


end H1

end JSPPenrose.SurfaceEnergy
