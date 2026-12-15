module

public import JSPPenrose.EllipticCoordinateOperator
public import EllipticPdes.Sobolev.Basic
public import EllipticPdes.Sobolev.Graph
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.MetricSpace.Holder

/-!
Finitely many positive real coordinate exponents give a common positive
Holder exponent for the actual vector field. Restricting to a ball of
radius at most one half permits decreasing all coordinate exponents.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Metric Set
open scoped BigOperators ContDiff Topology NNReal ENNReal RealInnerProductSpace

theorem exists_vector_holder_of_coordinate_bounds
    (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (field : SpatialPoint → SpatialPoint)
    (hcoordinate : ∀ index : SpatialIndex, ∃ exponent > (0 : ℝ), ∃ constant ≥ (0 : ℝ),
      ∀ first ∈ ball center radius, ∀ second ∈ ball center radius,
        |field second index - field first index| ≤ constant * dist second first ^ exponent) :
    ∃ innerRadius > (0 : ℝ), innerRadius ≤ radius ∧
      ∃ exponent : ℝ≥0, 0 < exponent ∧ exponent ≤ 1 ∧
        ∃ constant : ℝ≥0, HolderOnWith constant exponent field (ball center innerRadius) := by
  classical
  choose exponent hexponent constant hconstant hbound using hcoordinate
  let minimum := Finset.univ.inf' Finset.univ_nonempty exponent
  have hminimum : 0 < minimum := (Finset.lt_inf'_iff _).mpr (fun index _ => hexponent index)
  let common : ℝ := min 1 minimum
  have hcommon : 0 < common := lt_min zero_lt_one hminimum
  have hcommonOne : common ≤ 1 := min_le_left _ _
  have hcommonIndex (index : SpatialIndex) : common ≤ exponent index :=
    (min_le_right _ _).trans (Finset.inf'_le exponent (Finset.mem_univ index))
  let modulus : ℝ := ∑ index : SpatialIndex, constant index
  have hmodulus : 0 ≤ modulus := Finset.sum_nonneg (fun index _ => hconstant index)
  let holderExponent : ℝ≥0 := .mk common hcommon.le
  let holderConstant : ℝ≥0 := .mk modulus hmodulus
  refine ⟨min radius (1 / 2), lt_min hradius (by norm_num), min_le_left _ _,
    holderExponent, by exact_mod_cast hcommon, by exact_mod_cast hcommonOne,
    holderConstant, ?_⟩
  have hnorm (first second : SpatialPoint)
      (hfirst : first ∈ ball center (min radius (1 / 2)))
      (hsecond : second ∈ ball center (min radius (1 / 2))) :
      ‖field first - field second‖ ≤ modulus * dist first second ^ common := by
    have hfirstOuter := ball_subset_ball (min_le_left radius (1 / 2)) hfirst
    have hsecondOuter := ball_subset_ball (min_le_left radius (1 / 2)) hsecond
    have hsmall : dist first second ≤ 1 := by
      have hfirstSmall := ball_subset_ball (min_le_right radius (1 / 2)) hfirst
      have hsecondSmall := ball_subset_ball (min_le_right radius (1 / 2)) hsecond
      have htriangle := dist_triangle first center second
      rw [dist_comm center second] at htriangle
      change dist first center < (1 / 2 : ℝ) at hfirstSmall
      change dist second center < (1 / 2 : ℝ) at hsecondSmall
      linarith
    have hentry (index : SpatialIndex) :
        |field first index - field second index| ≤ constant index * dist first second ^ common :=
      (hbound index second hsecondOuter first hfirstOuter).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hsmall hcommon.le (hcommonIndex index))
          (hconstant index))
    have hdecomposition : field first - field second =
        ∑ index : SpatialIndex, EuclideanSpace.single index (field first index - field second index) := by
      ext index
      simp [Finset.sum_apply, PiLp.sub_apply, PiLp.single_apply]
    calc
      ‖field first - field second‖ =
          ‖∑ index : SpatialIndex, EuclideanSpace.single index (field first index - field second index)‖ :=
        congrArg norm hdecomposition
      _ ≤ ∑ index : SpatialIndex,
          ‖EuclideanSpace.single index (field first index - field second index)‖ := norm_sum_le _ _
      _ = ∑ index : SpatialIndex, |field first index - field second index| := by
        simp only [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]
      _ ≤ ∑ index : SpatialIndex, constant index * dist first second ^ common :=
        Finset.sum_le_sum (fun index _ => hentry index)
      _ = modulus * dist first second ^ common := (Finset.sum_mul ..).symm
  intro first hfirst second hsecond
  calc
    edist (field first) (field second) = ENNReal.ofReal ‖field first - field second‖ := by
      rw [edist_dist, dist_eq_norm]
    _ ≤ ENNReal.ofReal (modulus * dist first second ^ common) :=
      ENNReal.ofReal_le_ofReal (hnorm first second hfirst hsecond)
    _ = (holderConstant : ℝ≥0∞) * edist first second ^ (holderExponent : ℝ) := by
      change ENNReal.ofReal ((holderConstant : ℝ) * dist first second ^ (holderExponent : ℝ)) = _
      rw [ENNReal.ofReal_mul holderConstant.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg holderExponent.coe_nonneg]

theorem exists_gradient_holder_of_partial_bounds
    (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius) (function : SpatialPoint → ℝ)
    (hpartial : ∀ index : SpatialIndex, ∃ exponent > (0 : ℝ), ∃ constant ≥ (0 : ℝ),
      ∀ first ∈ ball center radius, ∀ second ∈ ball center radius,
        |EllipticPdes.Sobolev.partialD index function second -
          EllipticPdes.Sobolev.partialD index function first| ≤
            constant * dist second first ^ exponent) :
    ∃ innerRadius > (0 : ℝ), innerRadius ≤ radius ∧
      ∃ exponent : ℝ≥0, 0 < exponent ∧ exponent ≤ 1 ∧
        ∃ constant : ℝ≥0, HolderOnWith constant exponent (gradient function) (ball center innerRadius) := by
  apply exists_vector_holder_of_coordinate_bounds center hradius (gradient function)
  have hgradient (point : SpatialPoint) (index : SpatialIndex) :
      gradient function point index = EllipticPdes.Sobolev.partialD index function point := by
    have h := inner_gradient_left (f := function) (x := point) (y := EuclideanSpace.single index 1)
    simpa only [EuclideanSpace.inner_single_right, conj_trivial, one_mul,
      EllipticPdes.Sobolev.partialD_apply] using h
  simpa only [hgradient] using hpartial

end

end JSPPenrose
