module

public import JSPPenrose.WeakH3C1Representative
public import JSPPenrose.SourceH2Iterated
public import JSPPenrose.ClassicalHalfBallWeakJets

/-!
Interior H2 classes supply bounded values, L6 first derivatives and L2
second derivatives on smaller balls. These are the actual weak fields
used by the scalar product and composition rules.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.InteriorSobolevAlgebra

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators Topology ContDiff NNReal ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.WeakRegularizedSource

theorem family_weak_gradient
    {region : Set SpatialPoint} {order : ℕ} {value : L2D region}
    (family : HasIteratedWeakDerivOn region order value)
    (indices : List SpatialIndex) (hindices : indices.length < order) :
    HasWeakGradOn region (family.D indices) (fun index => family.D (index :: indices)) := by
  intro test htest hsupport hsubset index
  exact family.D_step index indices hindices test htest hsupport hsubset

theorem memLp_top_of_ball_H2
    (base : SpatialPoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius)
    (value : L2D (ball base outerRadius))
    (family : HasIteratedWeakDerivOn (ball base outerRadius) 2 value) :
    MemLp value ∞ (volume.restrict (ball base radius)) := by
  let middle := (radius + outerRadius) / 2
  have hmiddle : radius < middle := by dsimp only [middle]; linarith
  have houter : middle < outerRadius := by dsimp only [middle]; linarith
  have hweak : HasWeakGradOn (ball base outerRadius) value (fun index => family.D [index]) := by
    intro test htest hsupport hsubset index
    exact family.hasWeakDerivOn_D_singleton index test htest hsupport hsubset
  obtain ⟨representative, hrepresentative, _constant, hholder⟩ :=
    JSPPenrose.exists_holder_representative_of_L2_second_weak_derivatives base
      (hradius.trans hmiddle) houter value (fun index => family.D [index])
      (fun index direction => family.D [direction, index]) hweak
      (fun index => family_weak_gradient family [index] (by simp)) (Lp.memLp value)
      (fun index => Lp.memLp (family.D [index]))
      (fun index direction => Lp.memLp (family.D [direction, index]))
  have hcompact : closedBall base radius ⊆ ball base middle := closedBall_subset_ball hmiddle
  obtain ⟨bound, hbound⟩ := (isCompact_closedBall base radius).exists_bound_of_continuousOn
    ((hholder.continuousOn (by norm_num)).mono hcompact)
  apply memLp_top_of_bound
    ((Lp.memLp value).mono_measure (Measure.restrict_mono (ball_subset_ball hradii.le) le_rfl)).aestronglyMeasurable
    bound
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hmiddle.le) hrepresentative,
    ae_restrict_mem isOpen_ball.measurableSet] with point hequal hpoint
  rw [← hequal]
  exact hbound point (ball_subset_closedBall hpoint)

theorem scalarH2Data_of_ball_H2
    (base : SpatialPoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius)
    (value : L2D (ball base outerRadius))
    (family : HasIteratedWeakDerivOn (ball base outerRadius) 2 value) :
    Nonempty (ScalarH2Data (ball base radius) isOpen_ball value) := by
  let region := ball base radius
  let outer := ball base outerRadius
  have hsubset : region ⊆ outer := ball_subset_ball hradii.le
  letI : IsFiniteMeasure (volume.restrict region) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (ball_subset_closedBall : region ⊆ closedBall base radius)).trans_lt
      (isCompact_closedBall base radius).measure_lt_top⟩
  have hvalueTop := memLp_top_of_ball_H2 base hradius hradii value family
  have hvalue : MemLp value 2 (volume.restrict region) :=
    (Lp.memLp value).mono_measure (Measure.restrict_mono hsubset le_rfl)
  have hweak : HasWeakGradOn outer value (fun index => family.D [index]) := by
    intro test htest hsupport htarget index
    exact family.hasWeakDerivOn_D_singleton index test htest hsupport htarget
  have hfirstWeak (index : SpatialIndex) := family_weak_gradient family [index] (by simp)
  obtain ⟨_constant, hsix⟩ := EllipticPdes.Embedding.exists_eLpNorm_six_le base hradius hradii
  have hfirstSix (index : SpatialIndex) : MemLp (family.D [index]) 6 (volume.restrict region) :=
    (hsix (family.D [index]) (fun next => family.D [next, index])
      (Lp.memLp (family.D [index])) (fun next => Lp.memLp (family.D [next, index]))
      (hfirstWeak index)).1
  have hsecond (index direction : SpatialIndex) : MemLp (family.D [direction, index]) 2
      (volume.restrict region) :=
    (Lp.memLp (family.D [direction, index])).mono_measure (Measure.restrict_mono hsubset le_rfl)
  have hfirstLocal (index : SpatialIndex) : LocallyIntegrableOn (family.D [index]) region volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hfirstSix index).integrable (by norm_num)).locallyIntegrable
  have hvalueLocal : LocallyIntegrableOn value region volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hvalue.integrable (by norm_num)).locallyIntegrable
  refine ⟨{
    derivative := fun index => family.D [index]
    secondDerivative := fun index => gradCLM (fun next => family.D [next, index])
    value_top := hvalueTop
    weak_derivative := (hasWeakGradOn_iff_hasWeakFDerivOn isOpen_ball hvalueLocal hfirstLocal).mp (hweak.mono hsubset)
    derivative_six := hfirstSix
    weak_second := ?_
    second_two := ?_
  }⟩
  · intro index
    apply (hasWeakGradOn_iff_hasWeakFDerivOn isOpen_ball (hfirstLocal index)
      (fun next => locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hsecond index next).integrable (by norm_num)).locallyIntegrable)).mp
    exact (hfirstWeak index).mono hsubset
  · intro index
    exact (memLp_gradCLM_of_forall (by norm_num) (hsecond index)).1

theorem product_of_ball_H2
    (base : SpatialPoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius)
    (first second : L2D (ball base outerRadius))
    (hfirst : HasIteratedWeakDerivOn (ball base outerRadius) 2 first)
    (hsecond : HasIteratedWeakDerivOn (ball base outerRadius) 2 second) :
    ∃ product : L2D (ball base radius),
      product =ᵐ[volume.restrict (ball base radius)] (fun point => first point * second point) ∧
      Nonempty (HasIteratedWeakDerivOn (ball base radius) 2 product) := by
  let region := ball base radius
  letI : IsFiniteMeasure (volume.restrict region) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (ball_subset_closedBall : region ⊆ closedBall base radius)).trans_lt
      (isCompact_closedBall base radius).measure_lt_top⟩
  obtain ⟨firstData⟩ := scalarH2Data_of_ball_H2 base hradius hradii first hfirst
  obtain ⟨secondData⟩ := scalarH2Data_of_ball_H2 base hradius hradii second hsecond
  obtain ⟨hproduct, family, _bound, _hnonnegative, _hbound⟩ :=
    exists_iterated_H2_of_scalarH2Data region isOpen_ball
      (fun point => first point * second point) (firstData.mul secondData)
  exact ⟨hproduct.toLp _, hproduct.coeFn_toLp, ⟨family⟩⟩

end

end JSPPenrose.InteriorSobolevAlgebra
