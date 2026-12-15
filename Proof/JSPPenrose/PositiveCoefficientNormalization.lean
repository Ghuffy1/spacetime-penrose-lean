module

public import JSPPenrose.LinearAffineDivergence
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.Order

/-!
The positive square root of the coefficient at a chosen point gives an
invertible affine chart in which that coefficient is the identity.
Continuity gives a near-identity bound on a smaller ball in that chart.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Metric
open scoped Topology RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator NNReal

variable {dimension : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin dimension)

theorem exists_positive_coefficient_normalization
    (coefficient : V → V →L[ℝ] V) (center : V)
    (hcontinuous : ContinuousAt coefficient center)
    (hsymmetric : (coefficient center : V →ₗ[ℝ] V).IsSymmetric)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hcoercive : ∀ vector : V,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient center vector) vector) :
    ∃ linear : V ≃L[ℝ] V,
      (linear : V →ₗ[ℝ] V).IsSymmetric ∧
      (linear : V →L[ℝ] V).comp (linear : V →L[ℝ] V) = coefficient center ∧
      (linear.symm : V →L[ℝ] V).comp
        ((coefficient center).comp (linear.symm : V →L[ℝ] V).adjoint) =
          ContinuousLinearMap.id ℝ V ∧
      ∀ tolerance : ℝ, 0 < tolerance → ∃ radius : ℝ, 0 < radius ∧
        ∀ point ∈ ball (0 : V) radius,
          ‖(linear.symm : V →L[ℝ] V).comp
            ((coefficient (linear point + center)).comp
              (linear.symm : V →L[ℝ] V).adjoint) -
                ContinuousLinearMap.id ℝ V‖ ≤ tolerance := by
  classical
  let matrixEquiv := Matrix.toEuclideanCLM (n := Fin dimension) (𝕜 := ℝ)
  let matrix := matrixEquiv.symm (coefficient center)
  have hmatrixMap : matrixEquiv matrix = coefficient center :=
    matrixEquiv.apply_symm_apply _
  have hpositive : (coefficient center).IsPositive := by
    apply (ContinuousLinearMap.isPositive_iff _).mpr
    refine ⟨hsymmetric, fun vector => ?_⟩
    exact (mul_nonneg hellipticity.le (sq_nonneg ‖vector‖)).trans (hcoercive vector)
  have hmatrixPositive : matrix.PosSemidef := by
    apply Matrix.isPositive_toEuclideanLin_iff.mp
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    apply (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
    change (matrixEquiv matrix).IsPositive
    rwa [hmatrixMap]
  have hunit : IsUnit (coefficient center) := by
    apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (coefficient center)
      (c := (⟨ellipticity, hellipticity.le⟩ : ℝ≥0))
      (show (0 : ℝ≥0) < ⟨ellipticity, hellipticity.le⟩ from hellipticity)
    intro vector
    change ‖vector‖ ^ 2 * ellipticity ≤ ‖inner ℝ (coefficient center vector) vector‖
    calc
      _ = ellipticity * ‖vector‖ ^ 2 := mul_comm _ _
      _ ≤ inner ℝ (coefficient center vector) vector := hcoercive vector
      _ ≤ ‖inner ℝ (coefficient center vector) vector‖ := by
        simpa only [Real.norm_eq_abs] using le_abs_self (inner ℝ (coefficient center vector) vector)
  have hmatrixUnit : IsUnit matrix := hunit.map matrixEquiv.symm
  have hmatrixDefinite : matrix.PosDef := hmatrixPositive.posDef_iff_isUnit.mpr hmatrixUnit
  let root := CFC.sqrt matrix
  have hrootSquare : root * root = matrix :=
    CFC.sqrt_mul_sqrt_self matrix hmatrixDefinite.posSemidef.nonneg
  have hrootPositive : root.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg matrix)
  have hrootUnit : IsUnit root :=
    isUnit_mul_self_iff.mp (hrootSquare.symm ▸ hmatrixUnit)
  have hoperatorUnit : IsUnit (matrixEquiv root) := hrootUnit.map matrixEquiv
  let linear : V ≃L[ℝ] V := ContinuousLinearEquiv.ofUnit hoperatorUnit.unit
  have hlinear : (linear : V →L[ℝ] V) = matrixEquiv root := by
    apply ContinuousLinearMap.ext
    intro vector
    change (hoperatorUnit.unit : V →L[ℝ] V) vector = matrixEquiv root vector
    rw [hoperatorUnit.unit_spec]
  have hlinearSymmetric : (linear : V →ₗ[ℝ] V).IsSymmetric := by
    have hself := IsSelfAdjoint.map matrixEquiv hrootPositive.isHermitian.isSelfAdjoint
    change ((linear : V →L[ℝ] V) : V →ₗ[ℝ] V).IsSymmetric
    rw [hlinear]
    exact hself.isSymmetric
  have hsquare : (linear : V →L[ℝ] V).comp (linear : V →L[ℝ] V) =
      coefficient center := by
    rw [hlinear]
    change matrixEquiv root * matrixEquiv root = coefficient center
    rw [← map_mul, hrootSquare, hmatrixMap]
  have hinverseAdjoint : (linear.symm : V →L[ℝ] V).adjoint =
      (linear.symm : V →L[ℝ] V) := by
    apply LinearMap.IsSymmetric.clm_adjoint_eq
    exact LinearMap.IsSymmetric.toLinearMap_symm
      (T := linear.toLinearEquiv) hlinearSymmetric
  have hnormalized : (linear.symm : V →L[ℝ] V).comp
      ((coefficient center).comp (linear.symm : V →L[ℝ] V).adjoint) =
        ContinuousLinearMap.id ℝ V := by
    rw [hinverseAdjoint, ← hsquare]
    ext vector
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearMap.id_apply]
  refine ⟨linear, hlinearSymmetric, hsquare, hnormalized, ?_⟩
  intro tolerance htolerance
  let conjugate : (V →L[ℝ] V) → (V →L[ℝ] V) := fun operator =>
    (linear.symm : V →L[ℝ] V).comp
      (operator.comp (linear.symm : V →L[ℝ] V).adjoint)
  have hconjugate : Continuous conjugate := by
    have hright : Continuous (fun operator : V →L[ℝ] V =>
        operator.comp (linear.symm : V →L[ℝ] V).adjoint) :=
      (continuous_id : Continuous (fun operator : V →L[ℝ] V => operator)).clm_comp_const _
    exact hright.const_clm_comp (linear.symm : V →L[ℝ] V)
  have haffine : ContinuousAt (fun point => linear point + center) (0 : V) := by
    fun_prop
  have hcoefficient : ContinuousAt (fun point => coefficient (linear point + center)) (0 : V) := by
    exact hcontinuous.comp_of_eq haffine (by simp)
  let normalized : V → (V →L[ℝ] V) := fun point => conjugate (coefficient (linear point + center))
  have hnormalizedContinuous : ContinuousAt normalized (0 : V) :=
    hconjugate.continuousAt.comp hcoefficient
  have hzero : normalized 0 = ContinuousLinearMap.id ℝ V := by
    simpa only [normalized, conjugate, map_zero, zero_add] using hnormalized
  obtain ⟨radius, hradius, hnear⟩ :=
    (Metric.continuousAt_iff.mp hnormalizedContinuous) tolerance htolerance
  refine ⟨radius, hradius, ?_⟩
  intro point hpoint
  have hbound := hnear hpoint
  change ‖normalized point - ContinuousLinearMap.id ℝ V‖ ≤ tolerance
  simpa only [hzero, dist_eq_norm] using hbound.le

end

end JSPPenrose.NonlinearEvans
