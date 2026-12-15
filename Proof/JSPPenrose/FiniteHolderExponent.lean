module

public import JSPPenrose.UniformPrincipalSourceHolder
public import Mathlib.Data.Fintype.Lattice

/-!
A finite family of local Holder estimates has a common positive exponent
on one smaller closed ball. The individual constants remain valid there.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Metric Set
open scoped NNReal Topology

theorem exists_common_holder_exponent_ball
    {Index Target : Type*} [Finite Index] [Nonempty Index] [PseudoMetricSpace Target]
    (family : Index → SpatialPoint → Target)
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (center : SpatialPoint) (hcenter : center ∈ region)
    (hholder : ∀ index, ∃ constant exponent : ℝ≥0, 0 < exponent ∧
      HolderOnWith constant exponent (family index) region) :
    ∃ radius > (0 : ℝ), closedBall center radius ⊆ region ∧
      ∃ exponent : ℝ≥0, 0 < exponent ∧ exponent ≤ 1 ∧
        ∀ index, ∃ constant : ℝ≥0,
          HolderOnWith constant exponent (family index) (closedBall center radius) := by
  classical
  choose constants exponents hpositive hestimates using hholder
  obtain ⟨minimumIndex, hminimum⟩ := Finite.exists_min exponents
  let exponent := min (exponents minimumIndex) 1
  have hexponent : 0 < exponent := lt_min (hpositive minimumIndex) (by norm_num)
  have hexponentOne : exponent ≤ 1 := min_le_right _ _
  have hrowExponent (index : Index) : exponent ≤ exponents index :=
    (min_le_left _ _).trans (hminimum index)
  obtain ⟨delta, hdelta, hdeltaSubset⟩ := Metric.mem_nhds_iff.mp (hregion.mem_nhds hcenter)
  let radius := min (delta / 2) (1 / 2)
  have hradius : 0 < radius := lt_min (half_pos hdelta) (by norm_num)
  have hradiusDelta : radius < delta := (min_le_left _ _).trans_lt (half_lt_self hdelta)
  have hradiusHalf : radius ≤ 1 / 2 := min_le_right _ _
  have hclosed : closedBall center radius ⊆ region :=
    (closedBall_subset_ball hradiusDelta).trans hdeltaSubset
  refine ⟨radius, hradius, hclosed, exponent, hexponent, hexponentOne, ?_⟩
  intro index
  refine ⟨constants index, ?_⟩
  have hbound : ∀ first ∈ closedBall center radius, ∀ second ∈ closedBall center radius,
      dist (family index first) (family index second) ≤
        (constants index : ℝ) * dist first second ^ (exponent : ℝ) := by
    intro first hfirst second hsecond
    have hdistance : dist first second ≤ 1 := by
      have htriangle := dist_triangle first center second
      have hfirstRadius := mem_closedBall.mp hfirst
      have hsecondRadius := mem_closedBall.mp hsecond
      rw [dist_comm center second] at htriangle
      linarith
    have hpower : dist first second ^ (exponents index : ℝ) ≤
        dist first second ^ (exponent : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hdistance exponent.coe_nonneg
        (by exact_mod_cast hrowExponent index)
    exact ((hestimates index).dist_le (hclosed hfirst) (hclosed hsecond)).trans
      (mul_le_mul_of_nonneg_left hpower (constants index).coe_nonneg)
  simpa only [Real.toNNReal_coe] using
    (CompactFlatHessian.holderOnWith_of_real_distance_bound
      (constants index : ℝ) (constants index).coe_nonneg exponent hbound)

end

end JSPPenrose
