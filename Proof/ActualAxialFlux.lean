module

public import ActualPoissonFlux
public import JSPPenrose.DeGiorgiUniformBound

/-! The scalar forcing is retained in the actual axial derivative equation. -/

@[expose] public section

namespace JSPPenrose.FixedAxis

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open NonlinearEvans

/-- The actual diagonal operator of the differentiated fixed-axis equation. -/
def diagonalOperator (axis : Fin 3) (coefficient : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun row =>
      (if row = axis then coefficient else 1) • EuclideanSpace.proj row)

@[simp] theorem diagonalOperator_apply (axis : Fin 3) (coefficient : ℝ)
    (vector : EuclideanSpace ℝ (Fin 3)) (row : Fin 3) :
    diagonalOperator axis coefficient vector row =
      (if row = axis then coefficient else 1) * vector row := rfl

theorem diagonalOperator_bounds (axis : Fin 3) (lower coefficient : ℝ)
    (hlower : 0 < lower) (hcoefficientLower : lower ≤ coefficient)
    (hcoefficientUpper : coefficient ≤ 1) :
    (∀ vector, lower * ‖vector‖ ^ 2 ≤
      inner ℝ (diagonalOperator axis coefficient vector) vector) ∧
      ‖diagonalOperator axis coefficient‖ ≤ 1 := by
  have hcoefficientNonnegative : 0 ≤ coefficient := hlower.le.trans hcoefficientLower
  have hlowerOne : lower ≤ 1 := hcoefficientLower.trans hcoefficientUpper
  constructor
  · intro vector
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    simp only [PiLp.inner_apply, Real.inner_apply, diagonalOperator_apply]
    apply Finset.sum_le_sum
    intro row _
    by_cases hrow : row = axis
    · simp only [hrow, ite_true]
      nlinarith [mul_le_mul_of_nonneg_right hcoefficientLower (sq_nonneg (vector row))]
    · simp only [hrow, ite_false, one_mul]
      nlinarith [mul_le_mul_of_nonneg_right hlowerOne (sq_nonneg (vector row))]
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro vector
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_le_sum
    intro row _
    rw [diagonalOperator_apply]
    by_cases hrow : row = axis
    · simp only [hrow, ite_true]
      have hcoefficientSquare : coefficient ^ 2 ≤ 1 := by nlinarith
      rw [mul_pow]
      simpa only [one_mul, hrow] using
        mul_le_mul_of_nonneg_right hcoefficientSquare (sq_nonneg (vector row))
    · simp only [hrow, ite_false, one_mul, le_refl]

theorem exists_inhomogeneous_derivative_graph_and_flux
    (region : Opens SpatialPoint) [IsFiniteMeasure (volume.restrict (region : Set SpatialPoint))]
    (function : SpatialPoint → ℝ)
    (first : SpatialIndex → SpatialPoint → ℝ)
    (second : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hfirst : EllipticPdes.HasWeakFDerivOn region function (gradCLM first) volume)
    (hsecond : ∀ row, EllipticPdes.HasWeakFDerivOn region (first row) (second row) volume)
    (hfirstLp : ∀ row, MemLp (first row) 2 (volume.restrict (region : Set SpatialPoint)))
    (hsecondLp : ∀ row column,
      MemLp (fun point => second row point (EuclideanSpace.single column 1))
        2 (volume.restrict (region : Set SpatialPoint)))
    (axis : SpatialIndex) (coefficient sourceValue : SpatialPoint → ℝ)
    (hsource : MemLp sourceValue 6 (volume.restrict (region : Set SpatialPoint)))
    (hequation : ∀ᵐ point ∂volume.restrict (region : Set SpatialPoint),
      (∑ row, second row point (EuclideanSpace.single row 1)) +
        (coefficient point - 1) * second axis point (EuclideanSpace.single axis 1) =
          sourceValue point) :
    ∃ graph : H1amb (region : Set SpatialPoint),
      graph ∈ W12 (region : Set SpatialPoint) ∧
      ((graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (region : Set SpatialPoint)] first axis) ∧
      (∀ row, (graph row.succ : SpatialPoint → ℝ) =ᵐ[volume.restrict (region : Set SpatialPoint)]
        fun point => second axis point (EuclideanSpace.single row 1)) ∧
      ∃ flux forcing : Lp SpatialPoint 2 (volume.restrict (region : Set SpatialPoint)),
        (forcing =ᵐ[volume.restrict (region : Set SpatialPoint)]
          fun point => sourceValue point • EuclideanSpace.single axis 1) ∧
        MemLp forcing 6 (volume.restrict (region : Set SpatialPoint)) ∧
        eLpNorm forcing 6 (volume.restrict (region : Set SpatialPoint)) = eLpNorm sourceValue 6 (volume.restrict (region : Set SpatialPoint)) ∧
        (flux =ᵐ[volume.restrict (region : Set SpatialPoint)] fun point =>
          diagonalOperator axis (coefficient point)
            (vectorOfClasses (fun row => graph row.succ) point) - forcing point) ∧
        (∀ test : H01 (region : Set SpatialPoint),
          inner ℝ flux (vectorOfClasses
            (fun row => (test : H1amb (region : Set SpatialPoint)) row.succ)) = 0) := by
  classical
  obtain ⟨graph, hgraph, hvalue, hpartials, poissonSource, flux, poissonForcing,
    hpoissonSource, hpoissonForcing, hflux, hweak⟩ :=
    exists_poisson_derivative_graph_and_flux region function first second
      hfirst hsecond hfirstLp hsecondLp axis
  let forcingValue : SpatialPoint → SpatialPoint := fun point =>
    sourceValue point • EuclideanSpace.single axis 1
  have hforcingSix : MemLp forcingValue 6 (volume.restrict (region : Set SpatialPoint)) := by
    apply MemLp.of_eval_piLp
    intro row
    simpa only [forcingValue, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul] using
      hsource.mul_const (if row = axis then 1 else 0)
  have hforcingTwo : MemLp forcingValue 2 (volume.restrict (region : Set SpatialPoint)) :=
    hforcingSix.mono_exponent (by norm_num)
  let forcing := hforcingTwo.toLp forcingValue
  have hforcing : (forcing : SpatialPoint → SpatialPoint) =ᵐ[volume.restrict (region : Set SpatialPoint)]
      forcingValue := hforcingTwo.coeFn_toLp
  have hforcingClassSix : MemLp forcing 6 (volume.restrict (region : Set SpatialPoint)) :=
    hforcingSix.ae_eq hforcing.symm
  refine ⟨graph, hgraph, hvalue, hpartials, flux, forcing, hforcing,
    hforcingClassSix, ?_, ?_, hweak⟩
  · apply eLpNorm_congr_norm_ae hforcingClassSix.aestronglyMeasurable hsource.aestronglyMeasurable
    filter_upwards [hforcing] with point hpoint
    rw [hpoint]
    simp only [forcingValue, norm_smul, PiLp.norm_single, norm_one, mul_one]
  · filter_upwards [hflux, hpoissonForcing, hpoissonSource, hforcing,
      vectorOfClasses_ae (fun row => graph row.succ), ae_all_iff.mpr hpartials,
      hequation] with point hfluxPoint hpoissonForcingPoint hsourcePoint hforcingPoint
        hvector hpartial hequationPoint
    rw [hfluxPoint, hpoissonForcingPoint, hsourcePoint, hforcingPoint, hvector]
    ext row
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.single_apply,
      diagonalOperator_apply, PiLp.toLp_apply, forcingValue, smul_eq_mul, hpartial]
    by_cases hrow : row = axis
    · subst row
      simp only [ite_true, mul_one]
      nlinarith
    · simp only [hrow, ite_false, mul_zero, neg_zero, sub_zero, one_mul]

end

end JSPPenrose.FixedAxis
