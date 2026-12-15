module

public import JSPPenrose.WeakL2VariableBound
public import JSPPenrose.EllipticOscillationIteration
public import EllipticPdes.Regularity.Interior.Support
public import Mathlib.Topology.Sequences

/-!
Uniform essential interval widths survive a weak L2 limit. Compactness
is used only for the two real endpoints at each fixed spatial scale.
Intersecting the resulting finite families restores nested intervals.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem weak_L2_limit_restriction
    {dimension : ℕ} {domain region : Set (EuclideanSpace ℝ (Fin dimension))}
    (hdomain : MeasurableSet domain) (hregion : MeasurableSet region) (hsubset : region ⊆ domain)
    (sequence : ℕ → L2D domain) (limit : L2D domain)
    (hweak : ∀ test : L2D domain,
      Tendsto (fun number => inner ℝ (sequence number) test) atTop (𝓝 (inner ℝ limit test))) :
    ∀ test : L2D region,
      Tendsto (fun number => inner ℝ
        (restrictL2 (Ω := region) (extendL2 hdomain (sequence number))) test) atTop
        (𝓝 (inner ℝ (restrictL2 (Ω := region) (extendL2 hdomain limit)) test)) := by
  intro test
  let lift : L2D domain := restrictL2 (Ω := domain) (extendL2 hregion test)
  have hpair (function : L2D domain) :
      inner ℝ (restrictL2 (Ω := region) (extendL2 hdomain function)) test = inner ℝ function lift := by
    rw [real_inner_comm, ← extendL2_inner_restrictL2, real_inner_comm, extendL2_inner_restrictL2]
  simpa only [hpair] using hweak lift

theorem nested_intervals_of_weak_L2_limit
    {dimension : ℕ} (center : EuclideanSpace ℝ (Fin dimension))
    {radius : ℝ} (hradius : 0 < radius)
    (sequence : ℕ → L2D (ball center radius)) (limit : L2D (ball center radius))
    (hweak : ∀ test : L2D (ball center radius),
      Tendsto (fun number => inner ℝ (sequence number) test) atTop (𝓝 (inner ℝ limit test)))
    (initialLower initialUpper bound rate : ℝ) (hinitialOrder : initialLower ≤ initialUpper)
    (hbound : 0 ≤ bound) (hrate : 0 ≤ rate)
    (hintervals : ∀ number index, ∃ lower upper,
      initialLower ≤ lower ∧ upper ≤ initialUpper ∧ lower ≤ upper ∧
      (∀ᵐ point ∂volume.restrict (ball center (quarterRadius radius index)),
        lower ≤ sequence number point ∧ sequence number point ≤ upper) ∧
      upper - lower ≤ bound * rate ^ index) :
    ∃ lower upper : ℕ → ℝ,
      Monotone lower ∧ Antitone upper ∧ (∀ index, lower index ≤ upper index) ∧
      (∀ index, ∀ᵐ point ∂volume.restrict (ball center (quarterRadius radius index)),
        lower index ≤ limit point ∧ limit point ≤ upper index) ∧
      ∀ index, upper index - lower index ≤ bound * rate ^ index := by
  classical
  have hsingle (index : ℕ) : ∃ lower upper,
      initialLower ≤ lower ∧ upper ≤ initialUpper ∧ lower ≤ upper ∧
      (∀ᵐ point ∂volume.restrict (ball center (quarterRadius radius index)),
        lower ≤ limit point ∧ limit point ≤ upper) ∧ upper - lower ≤ bound * rate ^ index := by
    choose lower upper hlower hupper horder hrange hwidth using fun number => hintervals number index
    let box := Icc initialLower initialUpper ×ˢ Icc initialLower initialUpper
    have hbox : IsCompact box := isCompact_Icc.prod isCompact_Icc
    have hpairs (number : ℕ) : (lower number, upper number) ∈ box :=
      ⟨⟨hlower number, (horder number).trans (hupper number)⟩,
        ⟨(hlower number).trans (horder number), hupper number⟩⟩
    obtain ⟨pair, hpair, indices, hindices, hpairLimit⟩ := hbox.tendsto_subseq hpairs
    have hlowerLimit : Tendsto (fun number => lower (indices number)) atTop (𝓝 pair.1) :=
      (continuous_fst.tendsto pair).comp hpairLimit
    have hupperLimit : Tendsto (fun number => upper (indices number)) atTop (𝓝 pair.2) :=
      (continuous_snd.tendsto pair).comp hpairLimit
    let region := ball center (quarterRadius radius index)
    have hsubset : region ⊆ ball center radius := ball_subset_ball (quarterRadius_le hradius.le index)
    let restrictedSequence : ℕ → L2D region := fun number =>
      restrictL2 (Ω := region) (extendL2 isOpen_ball.measurableSet (sequence (indices number)))
    let restrictedLimit : L2D region := restrictL2 (Ω := region) (extendL2 isOpen_ball.measurableSet limit)
    have hrestrictedWeak := weak_L2_limit_restriction isOpen_ball.measurableSet isOpen_ball.measurableSet
      hsubset (fun number => sequence (indices number)) limit
      (fun test => (hweak test).comp hindices.tendsto_atTop)
    have hrestrictedRange (number : ℕ) : ∀ᵐ point ∂volume.restrict region,
        lower (indices number) ≤ restrictedSequence number point ∧
          restrictedSequence number point ≤ upper (indices number) := by
      filter_upwards [hrange (indices number),
        coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
          hsubset (sequence (indices number))] with point hpoint hequal
      change (restrictL2 (Ω := region)
        (extendL2 isOpen_ball.measurableSet (sequence (indices number)))) point =
          sequence (indices number) point at hequal
      change lower (indices number) ≤ (restrictL2 (Ω := region)
        (extendL2 isOpen_ball.measurableSet (sequence (indices number)))) point ∧
          (restrictL2 (Ω := region)
            (extendL2 isOpen_ball.measurableSet (sequence (indices number)))) point ≤
              upper (indices number)
      rw [hequal]
      exact hpoint
    have hlimitRange := ae_interval_of_weak_L2_limit_variable_bounds restrictedSequence restrictedLimit
      (fun number => lower (indices number)) (fun number => upper (indices number)) pair.1 pair.2
      hlowerLimit hupperLimit hrestrictedRange hrestrictedWeak
    have hactualRange : ∀ᵐ point ∂volume.restrict region, pair.1 ≤ limit point ∧ limit point ≤ pair.2 := by
      filter_upwards [hlimitRange,
        coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
          hsubset limit] with point hpoint hequal
      change (restrictL2 (Ω := region) (extendL2 isOpen_ball.measurableSet limit)) point =
        limit point at hequal
      change pair.1 ≤ (restrictL2 (Ω := region)
        (extendL2 isOpen_ball.measurableSet limit)) point ∧
          (restrictL2 (Ω := region) (extendL2 isOpen_ball.measurableSet limit)) point ≤ pair.2
        at hpoint
      rw [hequal] at hpoint
      exact hpoint
    exact ⟨pair.1, pair.2, hpair.1.1, hpair.2.2,
      le_of_tendsto_of_tendsto' hlowerLimit hupperLimit (fun number => horder (indices number)),
      hactualRange, le_of_tendsto' (hupperLimit.sub hlowerLimit) (fun number => hwidth (indices number))⟩
  choose lower upper hlower hupper horder hrange hwidth using hsingle
  let nestedLower : ℕ → ℝ := Nat.rec (lower 0) (fun k prev => max prev (lower (k+1)))
  let nestedUpper : ℕ → ℝ := Nat.rec (upper 0) (fun k prev => min prev (upper (k+1)))
  have hlow (index : ℕ) : lower index ≤ nestedLower index := by
    cases index with
    | zero => exact le_rfl
    | succ index =>
        change lower (index + 1) ≤ max (nestedLower index) (lower (index + 1))
        exact le_max_right _ _
  have hhigh (index : ℕ) : nestedUpper index ≤ upper index := by
    cases index with
    | zero => exact le_rfl
    | succ index =>
        change min (nestedUpper index) (upper (index + 1)) ≤ upper (index + 1)
        exact min_le_right _ _
  have hnestedRange (index : ℕ) : ∀ᵐ point ∂volume.restrict (ball center (quarterRadius radius index)),
      nestedLower index ≤ limit point ∧ limit point ≤ nestedUpper index := by
    induction index with
    | zero => exact hrange 0
    | succ index hinduction =>
        have hsubset : ball center (quarterRadius radius (index + 1)) ⊆
            ball center (quarterRadius radius index) := by
          rw [quarterRadius_succ]
          exact ball_subset_ball (by linarith [quarterRadius_pos hradius index])
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubset hinduction,
          hrange (index + 1)] with point hprior hcurrent
        change max (nestedLower index) (lower (index + 1)) ≤ limit point ∧
          limit point ≤ min (nestedUpper index) (upper (index + 1))
        exact ⟨max_le hprior.1 hcurrent.1, le_min hprior.2 hcurrent.2⟩
  have hnestedOrder (index : ℕ) : nestedLower index ≤ nestedUpper index := by
    obtain ⟨point, _, hpoint⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (isOpen_ball.measure_ne_zero volume ⟨center, mem_ball_self (quarterRadius_pos hradius index)⟩)
      (hnestedRange index)
    exact hpoint.1.trans hpoint.2
  refine ⟨nestedLower, nestedUpper,
    monotone_nat_of_le_succ (fun index => by
      change nestedLower index ≤ max (nestedLower index) (lower (index + 1))
      exact le_max_left _ _),
    antitone_nat_of_succ_le (fun index => by
      change min (nestedUpper index) (upper (index + 1)) ≤ nestedUpper index
      exact min_le_left _ _), hnestedOrder, hnestedRange, ?_⟩
  intro index
  exact (sub_le_sub (hhigh index) (hlow index)).trans (hwidth index)

end

end JSPPenrose.DeGiorgi
