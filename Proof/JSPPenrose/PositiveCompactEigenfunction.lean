module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Topology.Sequences

/-!
A compact strongly positive operator on the continuous real functions of a
nonempty compact space has a strictly positive eigenfunction. The proof takes
the supremum of its nonnegative subeigenvalues and uses compactness once.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.PositiveCompactOperator

noncomputable section

open Filter Metric Set
open scoped Classical Topology

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]

def StronglyPositive (operator : C(S, ℝ) →L[ℝ] C(S, ℝ)) : Prop :=
  ∀ function : C(S, ℝ), (∀ point, 0 ≤ function point) → function ≠ 0 →
    ∀ point, 0 < operator function point

def subeigenvalues (operator : C(S, ℝ) →L[ℝ] C(S, ℝ)) : Set ℝ :=
  {value | 0 ≤ value ∧ ∃ function : C(S, ℝ),
    (∀ point, 0 ≤ function point) ∧ ‖function‖ = 1 ∧
      ∀ point, value * function point ≤ operator function point}

theorem map_nonnegative {operator : C(S, ℝ) →L[ℝ] C(S, ℝ)}
    (hstrong : StronglyPositive operator) {function : C(S, ℝ)}
    (hfunction : ∀ point, 0 ≤ function point) :
    ∀ point, 0 ≤ operator function point := by
  by_cases hzero : function = 0
  · intro point
    rw [hzero, map_zero]
    exact le_rfl
  · exact fun point => (hstrong function hfunction hzero point).le

theorem map_mono {operator : C(S, ℝ) →L[ℝ] C(S, ℝ)}
    (hstrong : StronglyPositive operator) {first second : C(S, ℝ)}
    (hle : ∀ point, first point ≤ second point) :
    ∀ point, operator first point ≤ operator second point := by
  have hnonnegative : ∀ point, 0 ≤ (second - first) point :=
    fun point => sub_nonneg.mpr (hle point)
  have hmap := map_nonnegative hstrong hnonnegative
  intro point
  have hpoint := hmap point
  change 0 ≤ operator (second - first) point at hpoint
  rw [map_sub, ContinuousMap.sub_apply] at hpoint
  exact sub_nonneg.mp hpoint

theorem norm_le_norm_of_nonnegative_le {first second : C(S, ℝ)}
    (hfirst : ∀ point, 0 ≤ first point) (hle : ∀ point, first point ≤ second point) :
    ‖first‖ ≤ ‖second‖ := by
  apply (ContinuousMap.norm_le first (norm_nonneg second)).mpr
  intro point
  rw [Real.norm_eq_abs, abs_of_nonneg (hfirst point)]
  exact (hle point).trans (second.apply_le_norm point)

theorem normalized_subeigenvalue {operator : C(S, ℝ) →L[ℝ] C(S, ℝ)}
    {value : ℝ} (hvalue : 0 ≤ value) {function : C(S, ℝ)}
    (hfunction : ∀ point, 0 ≤ function point) (hnonzero : function ≠ 0)
    (hsub : ∀ point, value * function point ≤ operator function point) :
    value ∈ subeigenvalues operator := by
  have hnorm : 0 < ‖function‖ := norm_pos_iff.mpr hnonzero
  refine ⟨hvalue, ‖function‖⁻¹ • function, ?_, ?_, ?_⟩
  · intro point
    change 0 ≤ ‖function‖⁻¹ * function point
    exact mul_nonneg (inv_nonneg.mpr hnorm.le) (hfunction point)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm),
      inv_mul_cancel₀ hnorm.ne']
  · intro point
    have hscaled := mul_le_mul_of_nonneg_left (hsub point) (inv_nonneg.mpr hnorm.le)
    rw [map_smul]
    change value * (‖function‖⁻¹ * function point) ≤ ‖function‖⁻¹ * operator function point
    simpa only [mul_left_comm] using hscaled

theorem subeigenvalue_le_norm {operator : C(S, ℝ) →L[ℝ] C(S, ℝ)}
    {value : ℝ} (hvalue : value ∈ subeigenvalues operator) : value ≤ ‖operator‖ := by
  rcases hvalue with ⟨hvalue, function, hfunction, hnorm, hsub⟩
  have hnormComparison : ‖value • function‖ ≤ ‖operator function‖ :=
    norm_le_norm_of_nonnegative_le (first := value • function) (second := operator function)
      (fun point => mul_nonneg hvalue (hfunction point)) hsub
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hvalue, hnorm, mul_one] at hnormComparison
  exact hnormComparison.trans (by simpa only [hnorm, mul_one] using operator.le_opNorm function)

theorem subeigenvalues_bddAbove (operator : C(S, ℝ) →L[ℝ] C(S, ℝ)) :
    BddAbove (subeigenvalues operator) :=
  ⟨‖operator‖, fun _ hvalue => subeigenvalue_le_norm hvalue⟩

theorem exists_positive_subeigenvalue {operator : C(S, ℝ) →L[ℝ] C(S, ℝ)}
    (hstrong : StronglyPositive operator) :
    ∃ value ∈ subeigenvalues operator, 0 < value := by
  have hone : ∀ point : S, 0 ≤ (1 : C(S, ℝ)) point := fun _ => zero_le_one
  have hpositive := hstrong 1 hone one_ne_zero
  obtain ⟨value, hvalue, hbound⟩ := isCompact_univ.exists_forall_le'
    (operator 1).continuous.continuousOn (fun point _ => hpositive point)
  refine ⟨value, ⟨hvalue.le, 1, hone, norm_one, ?_⟩, hvalue⟩
  intro point
  simpa only [ContinuousMap.one_apply, mul_one] using hbound point (mem_univ point)

theorem exists_maximal_positive_eigenfunction
    (operator : C(S, ℝ) →L[ℝ] C(S, ℝ)) (hcompact : IsCompactOperator operator)
    (hstrong : StronglyPositive operator) :
    ∃ value : ℝ, 0 < value ∧ ∃ function : C(S, ℝ),
      (∀ point, 0 < function point) ∧ operator function = value • function ∧
        ∀ other ∈ subeigenvalues operator, other ≤ value := by
  classical
  obtain ⟨positiveValue, hpositiveMember, hpositiveValue⟩ := exists_positive_subeigenvalue hstrong
  have hnonempty : (subeigenvalues operator).Nonempty := ⟨positiveValue, hpositiveMember⟩
  have hbounded := subeigenvalues_bddAbove operator
  let value := sSup (subeigenvalues operator)
  have hvalue : 0 < value := hpositiveValue.trans_le (le_csSup hbounded hpositiveMember)
  obtain ⟨values, _, hvaluesLimit, hvaluesMember⟩ := exists_seq_tendsto_sSup hnonempty hbounded
  have hwitness : ∀ index, ∃ function : C(S, ℝ),
      (∀ point, 0 ≤ function point) ∧ ‖function‖ = 1 ∧
        ∀ point, values index * function point ≤ operator function point :=
    fun index => (hvaluesMember index).2
  choose functions hnonnegative hnorm hsub using hwitness
  have hpositiveValues : ∀ index, 0 ≤ values index := fun index => (hvaluesMember index).1
  have hcompactImage : IsCompact (closure (operator '' closedBall (0 : C(S, ℝ)) 1)) :=
    hcompact.isCompact_closure_image_closedBall 1
  obtain ⟨function, _, indices, hindices, hlimit⟩ := hcompactImage.tendsto_subseq
    (x := fun index => operator (functions index)) (fun index =>
      subset_closure ⟨functions index, mem_closedBall_zero_iff.mpr (hnorm index).le, rfl⟩)
  have hvaluesSubsequence : Tendsto (fun index => values (indices index)) atTop (𝓝 value) :=
    hvaluesLimit.comp hindices.tendsto_atTop
  have hnormComparison : ∀ index, values index ≤ ‖operator (functions index)‖ := by
    intro index
    have h := norm_le_norm_of_nonnegative_le
      (first := values index • functions index) (second := operator (functions index))
      (fun point => mul_nonneg (hpositiveValues index) (hnonnegative index point)) (hsub index)
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hpositiveValues index),
      hnorm index, mul_one] using h
  have hfunctionNorm : value ≤ ‖function‖ :=
    le_of_tendsto_of_tendsto hvaluesSubsequence hlimit.norm
      (Eventually.of_forall fun index => hnormComparison (indices index))
  have hfunctionNonzero : function ≠ 0 := norm_pos_iff.mp (hvalue.trans_le hfunctionNorm)
  have hfunctionNonnegative : ∀ point, 0 ≤ function point := by
    intro point
    have hpointLimit := ((continuous_eval_const point).tendsto function).comp hlimit
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hpointLimit
      (Eventually.of_forall fun index => map_nonnegative hstrong (hnonnegative (indices index)) point)
  have hlimitSub : ∀ point, value * function point ≤ operator function point := by
    intro point
    have hpointLimit := ((continuous_eval_const point).tendsto function).comp hlimit
    have hsecondLimit := ((continuous_eval_const point).tendsto (operator function)).comp
      ((operator.continuous.tendsto function).comp hlimit)
    apply le_of_tendsto_of_tendsto (hvaluesSubsequence.mul hpointLimit) hsecondLimit
    exact Eventually.of_forall fun index => by
      change values (indices index) * operator (functions (indices index)) point ≤
        operator (operator (functions (indices index))) point
      have hordered := map_mono hstrong
        (first := values (indices index) • functions (indices index))
        (second := operator (functions (indices index))) (hsub (indices index)) point
      simpa only [map_smul, ContinuousMap.smul_apply, smul_eq_mul] using hordered
  let residual := operator function - value • function
  have hresidualNonnegative : ∀ point, 0 ≤ residual point :=
    fun point => sub_nonneg.mpr (hlimitSub point)
  have hresidualZero : residual = 0 := by
    by_contra hnonzero
    have hstrict := hstrong residual hresidualNonnegative hnonzero
    obtain ⟨gain, hgain, hgainBound⟩ := isCompact_univ.exists_forall_le'
      (operator residual).continuous.continuousOn (fun point _ => hstrict point)
    let image := operator function
    have himagePositive : ∀ point, 0 < image point := hstrong function hfunctionNonnegative hfunctionNonzero
    have himageNonzero : image ≠ 0 := by
      intro hzero
      obtain ⟨point⟩ := ‹Nonempty S›
      have hequal : image point = 0 := congrArg (fun f : C(S, ℝ) => f point) hzero
      exact (himagePositive point).ne' hequal
    let epsilon := gain / (‖image‖ + 1)
    have hdenominator : 0 < ‖image‖ + 1 := by positivity
    have hepsilon : 0 < epsilon := div_pos hgain hdenominator
    have hepsilonBound (point : S) : epsilon * image point ≤ gain := by
      calc
        epsilon * image point ≤ epsilon * (‖image‖ + 1) :=
          mul_le_mul_of_nonneg_left ((image.apply_le_norm point).trans (by linarith)) hepsilon.le
        _ = gain := div_mul_cancel₀ gain hdenominator.ne'
    have hresidualIdentity (point : S) :
        operator residual point = operator image point - value * image point := by
      dsimp only [residual, image]
      rw [map_sub, map_smul]
      rfl
    have hbetter : value + epsilon ∈ subeigenvalues operator :=
      normalized_subeigenvalue (add_nonneg hvalue.le hepsilon.le)
        (fun point => (himagePositive point).le) himageNonzero (by
          intro point
          have hbound := hgainBound point (mem_univ point)
          rw [hresidualIdentity] at hbound
          have heps := hepsilonBound point
          nlinarith)
    have hupper : value + epsilon ≤ value := le_csSup hbounded hbetter
    linarith
  have heigen : operator function = value • function := sub_eq_zero.mp hresidualZero
  have hfunctionPositive : ∀ point, 0 < function point := by
    intro point
    have hpoint := hstrong function hfunctionNonnegative hfunctionNonzero point
    rw [heigen] at hpoint
    change 0 < value * function point at hpoint
    exact (mul_pos_iff_of_pos_left hvalue).mp hpoint
  exact ⟨value, hvalue, function, hfunctionPositive, heigen, fun _ hother => le_csSup hbounded hother⟩

theorem exists_positive_eigenfunction
    (operator : C(S, ℝ) →L[ℝ] C(S, ℝ)) (hcompact : IsCompactOperator operator)
    (hstrong : StronglyPositive operator) :
    ∃ value : ℝ, 0 < value ∧ ∃ function : C(S, ℝ),
      (∀ point, 0 < function point) ∧ operator function = value • function := by
  obtain ⟨value, hvalue, function, hpositive, heigen, _⟩ :=
    exists_maximal_positive_eigenfunction operator hcompact hstrong
  exact ⟨value, hvalue, function, hpositive, heigen⟩

end

end JSPPenrose.PositiveCompactOperator
