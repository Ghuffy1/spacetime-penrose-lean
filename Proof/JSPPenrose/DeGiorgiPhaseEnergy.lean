module

public import JSPPenrose.LocalClampedGraph
public import JSPPenrose.DeGiorgiIntermediateValue

/-!
The low and high phases of an interval-clamped function supply the two
energy lower bounds in the intermediate-value estimate.
-/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open JSPPenrose.NonlinearEvans
open EllipticPdes.Sobolev

theorem phase_energy_bounds
    {X : Type*} [MeasurableSpace X] (measure : Measure X) [IsFiniteMeasure measure]
    (function : X → ℝ) (hmeasurable : Measurable function)
    (lower upper : ℝ) (hgap : lower < upper) (value : Lp ℝ 2 measure)
    (hvalue : value =ᵐ[measure] fun point => intervalClamp lower upper (function point)) :
    measure.real {point | function point ≤ lower} ≤ ‖oneClass measure - value‖ ^ 2 ∧
      measure.real {point | upper ≤ function point} ≤ ‖value‖ ^ 2 := by
  have hlow : MeasurableSet {point | function point ≤ lower} :=
    measurableSet_le hmeasurable measurable_const
  have hhigh : MeasurableSet {point | upper ≤ function point} :=
    measurableSet_le measurable_const hmeasurable
  constructor
  · rw [L2.norm_sq_eq_integral_sq]
    calc
      _ = ∫ point, {other | function other ≤ lower}.indicator (fun _ : X => (1 : ℝ)) point ∂measure := by
        rw [integral_indicator_const _ hlow, smul_eq_mul, mul_one]
      _ ≤ _ := by
        apply integral_mono_ae ((integrable_const (1 : ℝ)).indicator hlow)
          (Lp.memLp (oneClass measure - value)).integrable_sq
        filter_upwards [hvalue, oneClass_ae measure, Lp.coeFn_sub (oneClass measure) value]
          with point hvalueAt hone hsubtract
        by_cases hpoint : function point ≤ lower
        · rw [indicator_of_mem hpoint, hsubtract, Pi.sub_apply, hone, hvalueAt,
            intervalClamp_eq_zero hgap hpoint]
          norm_num
        · rw [indicator_of_notMem hpoint]
          exact sq_nonneg _
  · rw [L2.norm_sq_eq_integral_sq]
    calc
      _ = ∫ point, {other | upper ≤ function other}.indicator (fun _ : X => (1 : ℝ)) point ∂measure := by
        rw [integral_indicator_const _ hhigh, smul_eq_mul, mul_one]
      _ ≤ _ := by
        apply integral_mono_ae ((integrable_const (1 : ℝ)).indicator hhigh) (Lp.memLp value).integrable_sq
        filter_upwards [hvalue] with point hvalueAt
        by_cases hpoint : upper ≤ function point
        · rw [indicator_of_mem hpoint, hvalueAt, intervalClamp_eq_one hgap hpoint]
          norm_num
        · rw [indicator_of_notMem hpoint]
          exact sq_nonneg _

theorem transition_bound_for_clamped_graph
    {dimension : ℕ} (hdimension : 0 < dimension)
    (center : EuclideanSpace ℝ (Fin dimension))
    {innerRadius outerRadius bound phaseEnergy : ℝ}
    (hinner : 0 < innerRadius) (hgap : innerRadius < outerRadius)
    (hphase : 0 < phaseEnergy) :
    ∃ transitionBound > 0, ∀ (function : EuclideanSpace ℝ (Fin dimension) → ℝ),
      Measurable function → ∀ lower upper : ℝ, lower < upper →
      ∀ graph : W12 (Metric.ball center outerRadius), ‖graph‖ ≤ bound →
      ((graph : EllipticPdes.Sobolev.H1amb (Metric.ball center outerRadius)) 0
        =ᵐ[volume.restrict (Metric.ball center outerRadius)]
          fun point => intervalClamp lower upper (function point)) →
      phaseEnergy ≤ (volume.restrict (Metric.ball center innerRadius)).real
        {point | function point ≤ lower} →
      phaseEnergy ≤ (volume.restrict (Metric.ball center innerRadius)).real
        {point | upper ≤ function point} →
      transitionBound ≤ (volume.restrict (Metric.ball center innerRadius)).real
        {point | lower < function point ∧ function point < upper} := by
  obtain ⟨transitionBound, hpositive, htransition⟩ :=
    exists_uniform_transition_measure_lower_bound (bound := bound) hdimension center hinner hgap hphase
  refine ⟨transitionBound, hpositive, ?_⟩
  intro function hmeasurable lower upper hlevels graph hnorm hgraph hlow hhigh
  let value := localValueRestriction Metric.isOpen_ball.measurableSet (Metric.ball center innerRadius) graph
  have hrestricted := localValueRestriction_ae Metric.isOpen_ball.measurableSet
    Metric.isOpen_ball.measurableSet (Metric.ball_subset_ball hgap.le) graph
  have hlocal : value =ᵐ[volume.restrict (Metric.ball center innerRadius)]
      fun point => intervalClamp lower upper (function point) :=
    hrestricted.trans (ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hgap.le) hgraph)
  have henergies := phase_energy_bounds (volume.restrict (Metric.ball center innerRadius))
    function hmeasurable lower upper hlevels value hlocal
  have hrange : ∀ᵐ point ∂volume.restrict (Metric.ball center innerRadius),
      0 ≤ (graph : EllipticPdes.Sobolev.H1amb (Metric.ball center outerRadius)) 0 point ∧
        (graph : EllipticPdes.Sobolev.H1amb (Metric.ball center outerRadius)) 0 point ≤ 1 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hgap.le) hgraph]
      with point hpoint
    rw [hpoint]
    exact intervalClamp_bounds hlevels
  have hrawBound := htransition graph hnorm hrange (hhigh.trans henergies.2) (hlow.trans henergies.1)
  have hsets : {point | 0 < (graph : EllipticPdes.Sobolev.H1amb (Metric.ball center outerRadius)) 0 point ∧
        (graph : EllipticPdes.Sobolev.H1amb (Metric.ball center outerRadius)) 0 point < 1}
      =ᵐ[volume.restrict (Metric.ball center innerRadius)]
        {point | lower < function point ∧ function point < upper} := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hgap.le) hgraph]
      with point hpoint
    simp only [mem_setOf_eq, hpoint, intervalClamp_interior_iff hlevels]
  exact hrawBound.trans_eq (congrArg ENNReal.toReal (measure_congr hsets))

end

end JSPPenrose.DeGiorgi
