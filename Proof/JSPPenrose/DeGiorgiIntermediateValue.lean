module

public import JSPPenrose.LocalW12Restriction
public import JSPPenrose.ZeroWeakGradient
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
A uniform intermediate-value estimate for bounded local W12 graphs.
Compactness of the actual value restriction and the Sobolev level-set
identity rule out a binary limit with two nonvanishing phases.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev
open JSPPenrose.NonlinearEvans

def oneClass {X : Type*} [MeasurableSpace X] (measure : Measure X) [IsFiniteMeasure measure] :
    Lp ℝ 2 measure :=
  (memLp_const (1 : ℝ)).toLp (fun _ => 1)

theorem oneClass_ae {X : Type*} [MeasurableSpace X] (measure : Measure X)
    [IsFiniteMeasure measure] : (oneClass measure : X → ℝ) =ᵐ[measure] fun _ => 1 :=
  (memLp_const (1 : ℝ)).coeFn_toLp

def binaryDefect {X : Type*} [MeasurableSpace X] {measure : Measure X}
    [IsFiniteMeasure measure] (value : Lp ℝ 2 measure) : Lp ℝ 2 measure :=
  value ⊓ (oneClass measure - value)

theorem continuous_binaryDefect {X : Type*} [MeasurableSpace X] (measure : Measure X)
    [IsFiniteMeasure measure] : Continuous (binaryDefect (measure := measure)) :=
  continuous_id.inf (continuous_const.sub continuous_id)

theorem binaryDefect_ae {X : Type*} [MeasurableSpace X] {measure : Measure X}
    [IsFiniteMeasure measure] (value : Lp ℝ 2 measure) :
    (binaryDefect value : X → ℝ) =ᵐ[measure] fun point => min (value point) (1 - value point) := by
  filter_upwards [Lp.coeFn_inf value (oneClass measure - value),
    Lp.coeFn_sub (oneClass measure) value, oneClass_ae measure]
    with point hminimum hdifference hone
  change (value ⊓ (oneClass measure - value)) point = _
  rw [hminimum, Pi.inf_apply, hdifference, Pi.sub_apply, hone]

theorem binaryDefect_eq_zero_iff {X : Type*} [MeasurableSpace X] {measure : Measure X}
    [IsFiniteMeasure measure] (value : Lp ℝ 2 measure) :
    binaryDefect value = 0 ↔ ∀ᵐ point ∂measure, value point = 0 ∨ value point = 1 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  constructor
  · intro hzero
    filter_upwards [binaryDefect_ae value, hzero] with point hminimum hpoint
    have hequal : min (value point) (1 - value point) = 0 := hminimum.symm.trans hpoint
    by_cases hside : value point ≤ 1 - value point
    · exact Or.inl (by simpa only [min_eq_left hside] using hequal)
    · right
      rw [min_eq_right (le_of_not_ge hside)] at hequal
      linarith
  · intro hbinary
    filter_upwards [binaryDefect_ae value, hbinary] with point hminimum hpoint
    rw [hminimum]
    rcases hpoint with hzero | hone
    · norm_num [hzero]
    · norm_num [hone]

theorem binaryDefect_norm_sq_le_transition_measure
    {X : Type*} [MeasurableSpace X] {measure : Measure X} [IsFiniteMeasure measure]
    (value : Lp ℝ 2 measure) (hrange : ∀ᵐ point ∂measure, 0 ≤ value point ∧ value point ≤ 1) :
    ‖binaryDefect value‖ ^ 2 ≤ measure.real {point | 0 < value point ∧ value point < 1} := by
  let transition := {point | 0 < value point ∧ value point < 1}
  have hmeasurable : MeasurableSet transition :=
    (measurableSet_lt measurable_const (Lp.stronglyMeasurable value).measurable).inter
      (measurableSet_lt (Lp.stronglyMeasurable value).measurable measurable_const)
  have hindicator : Integrable (transition.indicator (fun _ : X => (1 : ℝ))) measure :=
    (integrable_const (1 : ℝ)).indicator hmeasurable
  rw [L2.norm_sq_eq_integral_sq]
  calc
    _ ≤ ∫ point, transition.indicator (fun _ : X => (1 : ℝ)) point ∂measure := by
      apply integral_mono_ae (Lp.memLp (binaryDefect value)).integrable_sq hindicator
      filter_upwards [binaryDefect_ae value, hrange] with point hdefect hpoint
      rw [hdefect]
      by_cases htransition : point ∈ transition
      · rw [indicator_of_mem htransition]
        have hlower : 0 ≤ min (value point) (1 - value point) := le_min hpoint.1 (by linarith)
        have hupper : min (value point) (1 - value point) ≤ 1 := (min_le_left _ _).trans hpoint.2
        nlinarith
      · rw [indicator_of_notMem htransition]
        have hendpoint : value point = 0 ∨ value point = 1 := by
          by_cases hpositive : 0 < value point
          · right
            have : ¬value point < 1 := fun h => htransition ⟨hpositive, h⟩
            exact le_antisymm hpoint.2 (le_of_not_gt this)
          · exact Or.inl (le_antisymm (le_of_not_gt hpositive) hpoint.1)
        rcases hendpoint with hzero | hone
        · norm_num [hzero]
        · norm_num [hone]
    _ = measure.real transition := by
      rw [integral_indicator_const _ hmeasurable, smul_eq_mul, mul_one]

theorem exists_uniform_binary_defect_lower_bound
    {dimension : ℕ} (hdimension : 0 < dimension)
    (center : EuclideanSpace ℝ (Fin dimension))
    {innerRadius outerRadius bound phaseEnergy : ℝ}
    (hinner : 0 < innerRadius) (hgap : innerRadius < outerRadius)
    (hphase : 0 < phaseEnergy) :
    ∃ defectBound > 0, ∀ graph : W12 (ball center outerRadius),
      ‖graph‖ ≤ bound →
      phaseEnergy ≤ ‖localValueRestriction isOpen_ball.measurableSet
        (ball center innerRadius) graph‖ ^ 2 →
      phaseEnergy ≤ ‖oneClass (volume.restrict (ball center innerRadius)) -
        localValueRestriction isOpen_ball.measurableSet (ball center innerRadius) graph‖ ^ 2 →
      defectBound ≤ ‖binaryDefect (localValueRestriction isOpen_ball.measurableSet
        (ball center innerRadius) graph)‖ ^ 2 := by
  classical
  by_contra! hfailure
  let restriction := localValueRestriction
    (isOpen_ball (x := center) (ε := outerRadius)).measurableSet (ball center innerRadius)
  let one := oneClass (volume.restrict (ball center innerRadius))
  have hcounterexample (number : ℕ) : ∃ graph : W12 (ball center outerRadius),
      ‖graph‖ ≤ bound ∧ phaseEnergy ≤ ‖restriction graph‖ ^ 2 ∧
      phaseEnergy ≤ ‖one - restriction graph‖ ^ 2 ∧
      ‖binaryDefect (restriction graph)‖ ^ 2 < 1 / ((number : ℝ) + 1) :=
    hfailure (1 / ((number : ℝ) + 1)) (by positivity)
  choose sequence hbound hfirst hsecond hsmall using hcounterexample
  obtain ⟨limit, indices, hindices, _, hweak, hstrong⟩ :=
    exists_local_strong_and_weak_subsequence center hinner.le hgap sequence hbound
  have hfirstLimit : phaseEnergy ≤ ‖restriction limit‖ ^ 2 :=
    ge_of_tendsto' (hstrong.norm.pow 2) (fun number => hfirst (indices number))
  have hsecondLimit : phaseEnergy ≤ ‖one - restriction limit‖ ^ 2 :=
    ge_of_tendsto' ((tendsto_const_nhds.sub hstrong).norm.pow 2)
      (fun number => hsecond (indices number))
  have hdefectLimit : Tendsto
      (fun number => ‖binaryDefect (restriction (sequence (indices number)))‖ ^ 2)
        atTop (𝓝 (‖binaryDefect (restriction limit)‖ ^ 2)) :=
    (((continuous_binaryDefect _).tendsto _).comp hstrong).norm.pow 2
  have hsmallLimit : Tendsto
      (fun number => (1 : ℝ) / ((indices number : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hindices.tendsto_atTop
  have hzeroLimit : Tendsto
      (fun number => ‖binaryDefect (restriction (sequence (indices number)))‖ ^ 2)
        atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmallLimit
      (fun _ => sq_nonneg _) (fun number => (hsmall (indices number)).le)
  have hdefectZero : binaryDefect (restriction limit) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique hdefectLimit hzeroLimit))
  have hbinary := (binaryDefect_eq_zero_iff (restriction limit)).mp hdefectZero
  let restricted := localGraphRestriction isOpen_ball.measurableSet
    (ball center innerRadius) (limit : H1amb (ball center outerRadius))
  have hrestricted : restricted ∈ W12 (ball center innerRadius) :=
    localGraphRestriction_mem_W12 isOpen_ball.measurableSet isOpen_ball.measurableSet
      (ball_subset_ball hgap.le) _ limit.property
  have hbinaryGraph : ∀ᵐ point ∂volume.restrict (ball center innerRadius),
      restricted 0 point = 0 ∨ restricted 0 point = 1 := hbinary
  obtain ⟨constant, hconstant⟩ := ae_constant_of_binary_weak_graph hdimension hinner
    restricted hrestricted 0 1 hbinaryGraph
  have hmeasure : volume (ball center innerRadius) ≠ 0 :=
    isOpen_ball.measure_ne_zero volume ⟨center, mem_ball_self hinner⟩
  letI : NeZero (volume.restrict (ball center innerRadius)) :=
    ⟨by intro hequal; exact hmeasure (Measure.restrict_eq_zero.mp hequal)⟩
  obtain ⟨point, hconstantAt, hbinaryAt⟩ := (hconstant.and hbinaryGraph).exists
  have hconstantLevel : constant = 0 ∨ constant = 1 := by
    rw [hconstantAt] at hbinaryAt
    exact hbinaryAt
  rcases hconstantLevel with hzero | hone
  · have hvalueZero : restriction limit = 0 := by
      have hvalueEq : restricted 0 = restriction limit :=
        localGraphRestriction_value (isOpen_ball (x := center) (ε := outerRadius)).measurableSet
          (ball center innerRadius) limit
      rw [← hvalueEq]
      apply Lp.eq_zero_iff_ae_eq_zero.mpr
      filter_upwards [hconstant] with point hpoint
      change restricted 0 point = 0
      exact hpoint.trans hzero
    rw [hvalueZero, norm_zero, zero_pow (by norm_num)] at hfirstLimit
    linarith
  · have hcomplementZero : one - restriction limit = 0 := by
      apply Lp.eq_zero_iff_ae_eq_zero.mpr
      filter_upwards [hconstant, oneClass_ae (volume.restrict (ball center innerRadius)),
        Lp.coeFn_sub one (restriction limit)] with point hvalue honeAt hdifference
      change (one - restriction limit) point = 0
      rw [hdifference, Pi.sub_apply]
      change oneClass (volume.restrict (ball center innerRadius)) point - restricted 0 point = 0
      rw [honeAt, hvalue, hone, sub_self]
    rw [hcomplementZero, norm_zero, zero_pow (by norm_num)] at hsecondLimit
    linarith

theorem exists_uniform_transition_measure_lower_bound
    {dimension : ℕ} (hdimension : 0 < dimension)
    (center : EuclideanSpace ℝ (Fin dimension))
    {innerRadius outerRadius bound phaseEnergy : ℝ}
    (hinner : 0 < innerRadius) (hgap : innerRadius < outerRadius)
    (hphase : 0 < phaseEnergy) :
    ∃ transitionBound > 0, ∀ graph : W12 (ball center outerRadius),
      ‖graph‖ ≤ bound →
      (∀ᵐ point ∂volume.restrict (ball center innerRadius),
        0 ≤ (graph : H1amb (ball center outerRadius)) 0 point ∧
          (graph : H1amb (ball center outerRadius)) 0 point ≤ 1) →
      phaseEnergy ≤ ‖localValueRestriction isOpen_ball.measurableSet
        (ball center innerRadius) graph‖ ^ 2 →
      phaseEnergy ≤ ‖oneClass (volume.restrict (ball center innerRadius)) -
        localValueRestriction isOpen_ball.measurableSet (ball center innerRadius) graph‖ ^ 2 →
      transitionBound ≤ (volume.restrict (ball center innerRadius)).real
        {point | 0 < (graph : H1amb (ball center outerRadius)) 0 point ∧
          (graph : H1amb (ball center outerRadius)) 0 point < 1} := by
  obtain ⟨transitionBound, hpositive, hbound⟩ :=
    exists_uniform_binary_defect_lower_bound hdimension center hinner hgap hphase
  refine ⟨transitionBound, hpositive, ?_⟩
  intro graph hgraph hrange hfirst hsecond
  let value := localValueRestriction isOpen_ball.measurableSet (ball center innerRadius) graph
  have hvalue := localValueRestriction_ae isOpen_ball.measurableSet isOpen_ball.measurableSet
    (ball_subset_ball hgap.le) graph
  have hrangeValue : ∀ᵐ point ∂volume.restrict (ball center innerRadius),
      0 ≤ value point ∧ value point ≤ 1 := by
    filter_upwards [hvalue, hrange] with point hequal hpoint
    simpa only [value, hequal] using hpoint
  have hmeasureEqual : (volume.restrict (ball center innerRadius)).real
      {point | 0 < value point ∧ value point < 1} =
      (volume.restrict (ball center innerRadius)).real
        {point | 0 < (graph : H1amb (ball center outerRadius)) 0 point ∧
          (graph : H1amb (ball center outerRadius)) 0 point < 1} := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hvalue] with point hequal
    simp only [mem_setOf_eq, value, hequal]
  exact (hbound graph hgraph hfirst hsecond).trans
    ((binaryDefect_norm_sq_le_transition_measure value hrangeValue).trans_eq hmeasureEqual)

end

end JSPPenrose.DeGiorgi
