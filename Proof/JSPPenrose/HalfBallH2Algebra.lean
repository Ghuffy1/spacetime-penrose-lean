module

public import JSPPenrose.LinearBoundaryAllOrders
public import JSPPenrose.SourceH2Iterated
public import JSPPenrose.ScalarHalfBallH4C2

/-!
Every genuine upper-half-ball H2 class has the bounded-value, L6-first-
derivative and L2-second-derivative data used by the scalar chain rule on
each smaller half-ball. Boundedness is derived from the H2 continuous
representative theorem. No pointwise regularity of the input is assumed.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators Topology ContDiff NNReal ENNReal

namespace JSPPenrose.HalfBallSobolevAlgebra

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection JSPPenrose.WeakRegularizedSource

private theorem weakGrad_of_family
    {region : Set SpatialPoint} {order : ℕ} {value : L2D region}
    (family : HasIteratedWeakDerivOn region order value)
    (indices : List SpatialIndex) (hindices : indices.length < order) :
    HasWeakGradOn region (family.D indices) (fun index => family.D (index :: indices)) := by
  intro test htest hsupport hsubset index
  exact family.D_step index indices hindices test htest hsupport hsubset

/-- H2 embeds in L∞ on smaller upper half-balls. -/
theorem memLp_top_of_halfBall_H2
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (value : L2D (openUpperHalfBall normal base outerRadius))
    (family : HasIteratedWeakDerivOn (openUpperHalfBall normal base outerRadius) 2 value) :
    MemLp value ∞ (volume.restrict (openUpperHalfBall normal base radius)) := by
  let middle := (radius + outerRadius) / 2
  have hmiddle : radius < middle := by dsimp only [middle]; linarith
  have houter : middle < outerRadius := by dsimp only [middle]; linarith
  have hmiddlePositive : 0 < middle := hradius.trans hmiddle
  have hweak : HasWeakGradOn (openUpperHalfBall normal base outerRadius) value
      (fun index => family.D [index]) := by
    intro test htest hsupport hsubset index
    exact family.hasWeakDerivOn_D_singleton index test htest hsupport hsubset
  have hfirst (index : SpatialIndex) := weakGrad_of_family family [index] (by simp)
  obtain ⟨representative, hrepresentative, hcontinuous⟩ :=
    JSPPenrose.exists_continuous_representative_of_halfBall_weakH2 normal base hbase
      hmiddlePositive houter value (fun index => family.D [index])
      (fun first second => family.D [second, first]) hweak hfirst (Lp.memLp value)
      (fun index => Lp.memLp (family.D [index]))
      (fun first second => Lp.memLp (family.D [second, first]))
  have hcompact : closedBall base radius ⊆ ball base middle := closedBall_subset_ball hmiddle
  obtain ⟨bound, hbound⟩ := (isCompact_closedBall base radius).exists_bound_of_continuousOn
    (hcontinuous.mono hcompact)
  have hsubset : openUpperHalfBall normal base radius ⊆ openUpperHalfBall normal base middle :=
    inter_subset_inter_left _ (ball_subset_ball hmiddle.le)
  have houterSubset : openUpperHalfBall normal base radius ⊆ openUpperHalfBall normal base outerRadius :=
    inter_subset_inter_left _ (ball_subset_ball hradii.le)
  apply memLp_top_of_bound
    ((Lp.memLp value).mono_measure (Measure.restrict_mono houterSubset le_rfl)).aestronglyMeasurable bound
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubset hrepresentative,
    ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet]
    with point hequal hpoint
  rw [← hequal]
  exact hbound point (ball_subset_closedBall hpoint.1)

/-- The H2 scalar chain-rule datum is constructed from genuine weak fields. -/
theorem scalarH2Data_of_halfBall_H2
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (value : L2D (openUpperHalfBall normal base outerRadius))
    (family : HasIteratedWeakDerivOn (openUpperHalfBall normal base outerRadius) 2 value) :
    Nonempty (ScalarH2Data (openUpperHalfBall normal base radius)
      (isOpen_openUpperHalfBall normal base radius) value) := by
  let region := openUpperHalfBall normal base radius
  let outer := openUpperHalfBall normal base outerRadius
  have hopen : IsOpen region := isOpen_openUpperHalfBall normal base radius
  have hsubset : region ⊆ outer := inter_subset_inter_left _ (ball_subset_ball hradii.le)
  let : IsFiniteMeasure (volume.restrict region) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (show region ⊆ closedBall base radius from
      inter_subset_left.trans ball_subset_closedBall)).trans_lt (isCompact_closedBall base radius).measure_lt_top⟩
  have hvalueTop := memLp_top_of_halfBall_H2 normal base hbase hradius hradii value family
  have hvalue : MemLp value 2 (volume.restrict region) :=
    (Lp.memLp value).mono_measure (Measure.restrict_mono hsubset le_rfl)
  have hfirstWeak (index : SpatialIndex) := weakGrad_of_family family [index] (by simp)
  have hweak : HasWeakGradOn outer value (fun index => family.D [index]) := by
    intro test htest hsupport htarget index
    exact family.hasWeakDerivOn_D_singleton index test htest hsupport htarget
  obtain ⟨_constant, hsix⟩ := exists_eLpNorm_six_le_halfBall normal base hbase hradius hradii
  have hfirstSix (index : SpatialIndex) : MemLp (family.D [index]) 6 (volume.restrict region) :=
    (hsix (family.D [index]) (fun next => family.D [next, index])
      (Lp.memLp (family.D [index])) (fun next => Lp.memLp (family.D [next, index]))
      (hfirstWeak index)).1
  have hsecond (first second : SpatialIndex) : MemLp (family.D [second, first]) 2
      (volume.restrict region) :=
    (Lp.memLp (family.D [second, first])).mono_measure (Measure.restrict_mono hsubset le_rfl)
  have hfirstLocal (index : SpatialIndex) : LocallyIntegrableOn (family.D [index]) region volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hfirstSix index).integrable (by norm_num)).locallyIntegrable
  have hvalueLocal : LocallyIntegrableOn value region volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hvalue.integrable (by norm_num)).locallyIntegrable
  refine ⟨{
    derivative := fun index => family.D [index]
    secondDerivative := fun index => gradCLM (fun next => family.D [next, index])
    value_top := hvalueTop
    weak_derivative := (hasWeakGradOn_iff_hasWeakFDerivOn hopen hvalueLocal hfirstLocal).mp (hweak.mono hsubset)
    derivative_six := hfirstSix
    weak_second := ?_
    second_two := ?_
  }⟩
  · intro index
    apply (hasWeakGradOn_iff_hasWeakFDerivOn hopen (hfirstLocal index)
      (fun next => locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hsecond index next).integrable (by norm_num)).locallyIntegrable)).mp
    exact (hfirstWeak index).mono hsubset
  · intro index
    exact (memLp_gradCLM_of_forall (by norm_num) (hsecond index)).1

/-- Two H2 classes have a genuine H2 product on each smaller upper half-ball. -/
theorem product_of_halfBall_H2
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (first second : L2D (openUpperHalfBall normal base outerRadius))
    (hfirst : HasIteratedWeakDerivOn (openUpperHalfBall normal base outerRadius) 2 first)
    (hsecond : HasIteratedWeakDerivOn (openUpperHalfBall normal base outerRadius) 2 second) :
    ∃ product : L2D (openUpperHalfBall normal base radius),
      product =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
        (fun point => first point * second point) ∧
      Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) 2 product) := by
  let region := openUpperHalfBall normal base radius
  let : IsFiniteMeasure (volume.restrict region) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (show region ⊆ closedBall base radius from
      inter_subset_left.trans ball_subset_closedBall)).trans_lt (isCompact_closedBall base radius).measure_lt_top⟩
  obtain ⟨firstData⟩ := scalarH2Data_of_halfBall_H2 normal base hbase hradius hradii first hfirst
  obtain ⟨secondData⟩ := scalarH2Data_of_halfBall_H2 normal base hbase hradius hradii second hsecond
  obtain ⟨hproduct, family, _bound, _hnonnegative, _hbound⟩ :=
    exists_iterated_H2_of_scalarH2Data region (isOpen_openUpperHalfBall normal base radius)
      (fun point => first point * second point) (firstData.mul secondData)
  exact ⟨hproduct.toLp _, hproduct.coeFn_toLp, ⟨family⟩⟩

end JSPPenrose.HalfBallSobolevAlgebra
