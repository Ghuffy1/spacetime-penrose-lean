import JSPPenrose.SurfaceClassicalDriftCoordinates
import Mathlib.Topology.Order.Compact

/-!
A fixed compact coordinate metric turns horizontal first and second derivative
bounds into a quantitative bound for its actual Laplacian.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open Matrix Set
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

theorem norm_partialDerivative_le_fderiv (function : SurfacePoint → ℝ)
    (point : SurfacePoint) (index : Fin 2) :
    ‖partialDerivative index function point‖ ≤ ‖fderiv ℝ function point‖ := by
  have hunit : ‖direction index‖ = 1 := by
    simp only [direction, EuclideanSpace.single, PiLp.norm_single, norm_one]
  simpa only [partialDerivative, hunit, mul_one] using
    (fderiv ℝ function point).le_opNorm (direction index)

theorem norm_secondPartial_le_second_fderiv (function : SurfacePoint → ℝ)
    {point : SurfacePoint} (hsmooth : ContDiffAt ℝ 2 function point) (first second : Fin 2) :
    ‖partialDerivative first (partialDerivative second function) point‖ ≤
      ‖fderiv ℝ (fderiv ℝ function) point‖ := by
  rw [classical_secondPartial_eq_fderiv_fderiv hsmooth]
  have hfirstUnit : ‖direction first‖ = 1 := by
    simp only [direction, EuclideanSpace.single, PiLp.norm_single, norm_one]
  have hsecondUnit : ‖direction second‖ = 1 := by
    simp only [direction, EuclideanSpace.single, PiLp.norm_single, norm_one]
  have hfirst := (fderiv ℝ (fderiv ℝ function) point).le_opNorm (direction first)
  have hsecond := (fderiv ℝ (fderiv ℝ function) point (direction first)).le_opNorm (direction second)
  rw [hfirstUnit, mul_one] at hfirst
  rw [hsecondUnit, mul_one] at hsecond
  exact hsecond.trans hfirst

def laplacianCoefficientBound (metric : MetricField) (point : SurfacePoint) : ℝ :=
  ∑ first, ∑ second, |(metric point)⁻¹ first second| *
    (1 + ∑ upper, |coordinateChristoffel metric point upper first second|)

theorem laplacianCoefficientBound_nonneg (metric : MetricField) (point : SurfacePoint) :
    0 ≤ laplacianCoefficientBound metric point := by
  unfold laplacianCoefficientBound
  positivity

theorem norm_coordinateLaplacian_le (metric : MetricField) (function : SurfacePoint → ℝ)
    {point : SurfacePoint} (hsmooth : ContDiffAt ℝ 2 function point)
    (bound : ℝ) (_hbound : 0 ≤ bound)
    (hfirst : ‖fderiv ℝ function point‖ ≤ bound)
    (hsecond : ‖fderiv ℝ (fderiv ℝ function) point‖ ≤ bound) :
    |coordinateLaplacian metric function point| ≤ laplacianCoefficientBound metric point * bound := by
  have hpartial (index : Fin 2) : ‖partialDerivative index function point‖ ≤ bound :=
    (norm_partialDerivative_le_fderiv function point index).trans hfirst
  have hsecondPartial (first second : Fin 2) :
      ‖partialDerivative first (partialDerivative second function) point‖ ≤ bound :=
    (norm_secondPartial_le_second_fderiv function hsmooth first second).trans hsecond
  have hconnection (first second : Fin 2) :
      ‖∑ upper, coordinateChristoffel metric point upper first second * partialDerivative upper function point‖ ≤
        (∑ upper, |coordinateChristoffel metric point upper first second|) * bound := by
    calc
      _ ≤ ∑ upper, ‖coordinateChristoffel metric point upper first second *
          partialDerivative upper function point‖ := norm_sum_le _ _
      _ ≤ ∑ upper, |coordinateChristoffel metric point upper first second| * bound := by
        apply Finset.sum_le_sum
        intro upper _
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hpartial upper) (abs_nonneg _)
      _ = _ := (Finset.sum_mul ..).symm
  have hhessian (first second : Fin 2) :
      ‖coordinateHessian metric function point first second‖ ≤
        (1 + ∑ upper, |coordinateChristoffel metric point upper first second|) * bound := by
    calc
      _ ≤ ‖partialDerivative first (partialDerivative second function) point‖ +
          ‖∑ upper, coordinateChristoffel metric point upper first second *
            partialDerivative upper function point‖ := norm_sub_le _ _
      _ ≤ bound + (∑ upper, |coordinateChristoffel metric point upper first second|) * bound :=
        add_le_add (hsecondPartial first second) (hconnection first second)
      _ = _ := by ring
  change ‖∑ first, ∑ second, (metric point)⁻¹ first second *
    coordinateHessian metric function point first second‖ ≤ _
  calc
    _ ≤ ∑ first, ‖∑ second, (metric point)⁻¹ first second *
        coordinateHessian metric function point first second‖ := norm_sum_le _ _
    _ ≤ ∑ first, ∑ second, ‖(metric point)⁻¹ first second *
        coordinateHessian metric function point first second‖ :=
      Finset.sum_le_sum (fun first _ => norm_sum_le _ _)
    _ ≤ ∑ first, ∑ second, |(metric point)⁻¹ first second| *
        ((1 + ∑ upper, |coordinateChristoffel metric point upper first second|) * bound) := by
      apply Finset.sum_le_sum
      intro first _
      apply Finset.sum_le_sum
      intro second _
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hhessian first second) (abs_nonneg _)
    _ = _ := by
      simp only [laplacianCoefficientBound, Finset.sum_mul, mul_assoc]

private theorem continuousAt_coordinate_sum {f : Fin 2 → SurfacePoint → ℝ} {x : SurfacePoint}
    (h : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ContinuousAt (f i) x) :
    ContinuousAt (fun p => ∑ i, f i p) x :=
  tendsto_finsetSum _ h

set_option maxHeartbeats 1200000 in
theorem laplacianCoefficientBound_continuousAt {metric : MetricField} {point : SurfacePoint}
    (hsmooth : ContDiffAt ℝ ∞ metric point) (hdet : (metric point).det ≠ 0) :
    ContinuousAt (laplacianCoefficientBound metric) point := by
  have hinverse := inverse_contDiffAt hsmooth hdet
  apply continuousAt_coordinate_sum
  intro first _
  apply continuousAt_coordinate_sum
  intro second _
  exact (((entryMap first second).contDiff.contDiffAt.comp point hinverse).continuousAt.abs).mul
    ((continuousAt_const (y := (1:ℝ))).add (continuousAt_coordinate_sum fun upper _ =>
      (classical_coordinateChristoffel_contDiffAt hsmooth hdet upper first second).continuousAt.abs))

theorem exists_compact_coordinateLaplacian_bound (metric : MetricField)
    {region : Set SurfacePoint} (hcompact : IsCompact region)
    (hsmooth : ∀ point ∈ region, ContDiffAt ℝ ∞ metric point)
    (hdet : ∀ point ∈ region, (metric point).det ≠ 0) :
    ∃ constant : ℝ, 0 < constant ∧ ∀ function : SurfacePoint → ℝ, ∀ point ∈ region,
      ContDiffAt ℝ 2 function point → ∀ bound : ℝ, 0 ≤ bound →
        ‖fderiv ℝ function point‖ ≤ bound → ‖fderiv ℝ (fderiv ℝ function) point‖ ≤ bound →
        |coordinateLaplacian metric function point| ≤ constant * bound := by
  obtain ⟨bound, hbound⟩ := hcompact.bddAbove_image (fun point hpoint =>
    (laplacianCoefficientBound_continuousAt (hsmooth point hpoint) (hdet point hpoint)).continuousWithinAt)
  let constant := |bound| + 1
  have hconstant : 0 < constant := by
    dsimp only [constant]
    linarith only [abs_nonneg bound]
  refine ⟨constant, hconstant, ?_⟩
  intro function point hpoint hfunction scale hscale hfirst hsecond
  have hcoefficient : laplacianCoefficientBound metric point ≤ constant := by
    have h := hbound (mem_image_of_mem (laplacianCoefficientBound metric) hpoint)
    dsimp only [constant]
    linarith only [h, le_abs_self bound]
  exact (norm_coordinateLaplacian_le metric function hfunction scale hscale hfirst hsecond).trans
    (mul_le_mul_of_nonneg_right hcoefficient hscale)

end

end JSPPenrose.SurfaceCalculus
