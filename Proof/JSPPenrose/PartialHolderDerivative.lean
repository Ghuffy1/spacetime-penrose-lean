module

public import JSPPenrose.ScalarEnergyEstimate
public import JSPPenrose.BoundaryCoordinateOperator
public import JSPPenrose.ReflectedTangentialCoefficient

/-! A common modulus for the three partial derivatives controls the full scalar derivative. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Metric Set
open scoped BigOperators RealInnerProductSpace
open EllipticPdes.Sobolev

theorem norm_fderiv_sub_le_sum_partialD
    (function : SpatialPoint → ℝ) (first second : SpatialPoint) :
    ‖fderiv ℝ function first - fderiv ℝ function second‖ ≤
      ∑ index : SpatialIndex, |partialD index function first - partialD index function second| := by
  have hnorm : ‖fderiv ℝ function first - fderiv ℝ function second‖ =
      ‖gradient function first - gradient function second‖ := by
    have h := (InnerProductSpace.toDual ℝ SpatialPoint).symm.norm_map
      (fderiv ℝ function first - fderiv ℝ function second)
    simpa only [map_sub, gradient] using h.symm
  have hcoordinate (point : SpatialPoint) (index : SpatialIndex) :
      gradient function point index = partialD index function point :=
    gradient_coordinate_apply function point index
  have hdecomposition : gradient function first - gradient function second =
      ∑ index : SpatialIndex, EuclideanSpace.single index
        (partialD index function first - partialD index function second) := by
    ext index
    simp [Finset.sum_apply, PiLp.sub_apply, PiLp.single_apply, hcoordinate]
  rw [hnorm, hdecomposition]
  exact (norm_sum_le _ _).trans_eq (by
    simp only [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs])

theorem fderiv_holder_bound_of_partialD_bound
    (function : SpatialPoint → ℝ) (region : Set SpatialPoint) (exponent constant : ℝ)
    (hpartial : ∀ index : SpatialIndex, ∀ first ∈ region, ∀ second ∈ region,
      |partialD index function second - partialD index function first| ≤
        constant * dist second first ^ exponent) :
    ∀ first ∈ region, ∀ second ∈ region,
      ‖fderiv ℝ function second - fderiv ℝ function first‖ ≤
        (3 * constant) * dist second first ^ exponent := by
  intro first hfirst second hsecond
  apply (norm_fderiv_sub_le_sum_partialD function second first).trans
  calc
    _ ≤ ∑ _index : SpatialIndex, constant * dist second first ^ exponent :=
      Finset.sum_le_sum (fun index _ => hpartial index first hfirst second hsecond)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring

theorem fderivWithin_holder_bound_of_partialD_bound
    (function : SpatialPoint → ℝ) (region : Set SpatialPoint)
    (hregion : UniqueDiffOn ℝ region)
    (hfunction : ∀ point ∈ region, DifferentiableAt ℝ function point)
    (exponent constant : ℝ)
    (hpartial : ∀ index : SpatialIndex, ∀ first ∈ region, ∀ second ∈ region,
      |partialD index function second - partialD index function first| ≤
        constant * dist second first ^ exponent) :
    ∀ first ∈ region, ∀ second ∈ region,
      dist (fderivWithin ℝ function region second) (fderivWithin ℝ function region first) ≤
        (3 * constant) * dist second first ^ exponent := by
  intro first hfirst second hsecond
  rw [(hfunction second hsecond).fderivWithin (hregion second hsecond),
    (hfunction first hfirst).fderivWithin (hregion first hfirst), dist_eq_norm]
  exact fderiv_holder_bound_of_partialD_bound function region exponent constant hpartial
    first hfirst second hsecond

end

end JSPPenrose
