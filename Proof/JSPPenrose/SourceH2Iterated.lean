module

public import JSPPenrose.WeakQuadraticSourceH2
public import EllipticPdes.Regularity.HigherWeakDeriv

/-!
The actual weak first and second derivatives of a scalar source assemble
into the list-indexed H2 family consumed by higher interior regularity.
The finite norm bound is obtained from the selected L2 classes.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators Topology ContDiff NNReal ENNReal

namespace JSPPenrose.WeakRegularizedSource

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.BoundaryH3

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 600000 in
theorem exists_iterated_H2_of_scalarH2Data
    (region : Set SpatialPoint) (hregion : IsOpen region)
    [IsFiniteMeasure (volume.restrict region)]
    (function : SpatialPoint → ℝ) (data : ScalarH2Data region hregion function) :
    ∃ hfunction : MemLp function 2 (volume.restrict region),
      ∃ derivatives : HasIteratedWeakDerivOn region 2 (hfunction.toLp function),
        ∃ bound : ℝ, 0 ≤ bound ∧ IteratedL2Bound derivatives bound := by
  have hfunction : MemLp function 2 (volume.restrict region) :=
    data.value_top.mono_exponent (by simp)
  have hfirst (index : SpatialIndex) : MemLp (data.derivative index) 2 (volume.restrict region) :=
    (data.derivative_six index).mono_exponent (by norm_num)
  let firstClass (index : SpatialIndex) := (hfirst index).toLp (data.derivative index)
  let second (index direction : SpatialIndex) (point : SpatialPoint) :=
    data.secondDerivative index point (spatialDirection direction)
  have hsecond (index direction : SpatialIndex) : MemLp (second index direction) 2 (volume.restrict region) := by
    have h := memLp_eval_clm (E := SpatialPoint) (μ := volume)
      (Ω := (⟨region, hregion⟩ : Opens SpatialPoint)) (G := data.secondDerivative index)
      (p := (2 : ℝ≥0∞)) (data.second_two index) (spatialDirection direction)
    exact h
  let secondClass (index direction : SpatialIndex) :=
    (hsecond index direction).toLp (second index direction)
  have hweakFirst : HasWeakGradOn region function data.derivative :=
    (hasWeakGradOn_iff_hasWeakFDerivOn hregion
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hfunction.integrable (by norm_num)).locallyIntegrable)
      (fun index => locallyIntegrableOn_of_locallyIntegrable_restrict ((hfirst index).integrable (by norm_num)).locallyIntegrable)).mpr
        data.weak_derivative
  have hfirstClass (index : SpatialIndex) : HasWeakDerivOn region index
      (hfunction.toLp function) (firstClass index) :=
    hasWeakDerivOn_of_hasWeakGradOn_toLp hfunction hfirst hweakFirst index
  have hsecondClass (index direction : SpatialIndex) : HasWeakDerivOn region direction
      (firstClass index) (secondClass index direction) := by
    have hweak := data.weak_second index (spatialDirection direction)
    have halong := (hasWeakDerivAlong_iff_hasWeakLineDerivOn hregion
      hweak.locallyIntegrableOn_fun hweak.locallyIntegrableOn).mpr hweak
    exact weakDerivOn_of_hasWeakDerivAlong (Subset.rfl : region ⊆ region) direction
      (hfirst index).coeFn_toLp (hsecond index direction).coeFn_toLp halong
  let firstFamily (index : SpatialIndex) : HasIteratedWeakDerivOn region 1 (firstClass index) :=
    HasIteratedWeakDerivOn.ofDeriv (hsecondClass index)
      (fun direction => HasIteratedWeakDerivOn.zero (secondClass index direction))
  let derivatives : HasIteratedWeakDerivOn region 2 (hfunction.toLp function) :=
    HasIteratedWeakDerivOn.ofDeriv hfirstClass firstFamily
  let bound := ‖hfunction.toLp function‖ + (∑ index : SpatialIndex, ‖firstClass index‖) +
    ∑ index : SpatialIndex, ∑ direction : SpatialIndex, ‖secondClass index direction‖
  have hbound : 0 ≤ bound := by dsimp only [bound]; positivity
  have hfirstSum : 0 ≤ ∑ index : SpatialIndex, ‖firstClass index‖ :=
    Finset.sum_nonneg (fun index _ => norm_nonneg (firstClass index))
  have hsecondSum : 0 ≤ ∑ index : SpatialIndex, ∑ direction : SpatialIndex, ‖secondClass index direction‖ :=
    Finset.sum_nonneg (fun index _ => Finset.sum_nonneg (fun direction _ => norm_nonneg (secondClass index direction)))
  have hvalueBound : ‖hfunction.toLp function‖ ≤ bound := by
    dsimp only [bound]
    linarith
  have hfirstBound (index : SpatialIndex) : ‖firstClass index‖ ≤ bound := by
    have hsingle : ‖firstClass index‖ ≤ ∑ next : SpatialIndex, ‖firstClass next‖ :=
      Finset.single_le_sum (fun next _ => norm_nonneg (firstClass next)) (Finset.mem_univ index)
    dsimp only [bound]
    linarith [norm_nonneg (hfunction.toLp function)]
  have hsecondBound (index direction : SpatialIndex) : ‖secondClass index direction‖ ≤ bound := by
    have hsingleDirection : ‖secondClass index direction‖ ≤ ∑ next : SpatialIndex, ‖secondClass index next‖ :=
      Finset.single_le_sum (fun next _ => norm_nonneg (secondClass index next)) (Finset.mem_univ direction)
    have hsingleIndex : (∑ next : SpatialIndex, ‖secondClass index next‖) ≤
        ∑ next : SpatialIndex, ∑ last : SpatialIndex, ‖secondClass next last‖ :=
      Finset.single_le_sum (fun next _ =>
        Finset.sum_nonneg (fun last _ => norm_nonneg (secondClass next last))) (Finset.mem_univ index)
    dsimp only [bound]
    linarith [norm_nonneg (hfunction.toLp function)]
  refine ⟨hfunction, derivatives, bound, hbound, ?_⟩
  apply IteratedL2Bound.ofDeriv hvalueBound
  intro index
  apply IteratedL2Bound.ofDeriv (hfirstBound index)
  intro direction directions hlength
  have hnil : directions = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlength)
  subst directions
  exact hsecondBound index direction

end JSPPenrose.WeakRegularizedSource
