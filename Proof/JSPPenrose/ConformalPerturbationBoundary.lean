module

public import JSPPenrose.ConformalPerturbation
public import JSPPenrose.ConformalBoundaryConditions

/-!
The affine conformal family preserves every assigned weak horizon sign.
A negative inward derivative makes every assigned expansion strict.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Manifold
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem conformalPerturbation_boundaryExpansion_weighted (data : SmoothInitialData M) (direction : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction)
    (hnonnegative : ∀ point, 0 ≤ direction point) (parameter : ℝ) (hparameter : 0 ≤ parameter)
    (sign : HorizonSign) (point : BoundaryPoint M) :
    (1 + parameter * direction point.val) ^ 3 *
        (data.conformalPerturbation direction hsmooth hnonnegative parameter hparameter).boundaryUnitNormal.nullExpansion
          sign point =
      (1 + parameter * direction point.val) * data.boundaryUnitNormal.nullExpansion sign point +
        4 * parameter * mvfderiv (I := 𝓡∂ 3) direction point.val (data.boundaryUnitNormal.value point) := by
  have h := data.conformal_boundaryNullExpansion_weighted (fun x => 1 + parameter * direction x)
    (affineConformalFactor_smooth direction hsmooth parameter)
    (affineConformalFactor_pos direction hnonnegative parameter hparameter) sign point
  rw [affine_mvfderiv (hsmooth.mdifferentiableAt (by simp)) 1 parameter] at h
  simpa only [conformalPerturbation, smul_apply, smul_eq_mul, mul_assoc] using h

theorem conformalPerturbation_boundaryExpansion_nonpos (data : SmoothInitialData M) (direction : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction)
    (hnonnegative : ∀ point, 0 ≤ direction point) (parameter : ℝ) (hparameter : 0 ≤ parameter)
    (sign : HorizonSign) (point : BoundaryPoint M)
    (hboundary : data.boundaryUnitNormal.nullExpansion sign point ≤ 0)
    (hslope : mvfderiv (I := 𝓡∂ 3) direction point.val (data.boundaryUnitNormal.value point) ≤ 0) :
    (data.conformalPerturbation direction hsmooth hnonnegative parameter hparameter).boundaryUnitNormal.nullExpansion
      sign point ≤ 0 := by
  have hweighted := data.conformalPerturbation_boundaryExpansion_weighted direction hsmooth hnonnegative
    parameter hparameter sign point
  have hpositive := affineConformalFactor_pos direction hnonnegative parameter hparameter point.val
  have hfirst := mul_nonpos_of_nonneg_of_nonpos hpositive.le hboundary
  have hsecond := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hparameter) hslope
  have hpower := pow_pos hpositive 3
  nlinarith

theorem conformalPerturbation_boundaryExpansion_neg (data : SmoothInitialData M) (direction : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction)
    (hnonnegative : ∀ point, 0 ≤ direction point) (parameter : ℝ) (hparameter : 0 < parameter)
    (sign : HorizonSign) (point : BoundaryPoint M)
    (hboundary : data.boundaryUnitNormal.nullExpansion sign point ≤ 0)
    (hslope : mvfderiv (I := 𝓡∂ 3) direction point.val (data.boundaryUnitNormal.value point) < 0) :
    (data.conformalPerturbation direction hsmooth hnonnegative parameter hparameter.le).boundaryUnitNormal.nullExpansion
      sign point < 0 := by
  have hweighted := data.conformalPerturbation_boundaryExpansion_weighted direction hsmooth hnonnegative
    parameter hparameter.le sign point
  have hpositive := affineConformalFactor_pos direction hnonnegative parameter hparameter.le point.val
  have hfirst := mul_nonpos_of_nonneg_of_nonpos hpositive.le hboundary
  have hsecond := mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0 : ℝ) < 4) hparameter) hslope
  have hpower := pow_pos hpositive 3
  nlinarith

theorem conformalPerturbation_strictBoundary_of_marginal (data : SmoothInitialData M) (direction : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction)
    (hnonnegative : ∀ point, 0 ≤ direction point) (parameter : ℝ) (hparameter : 0 < parameter)
    (hboundary : data.HasMarginalBoundary)
    (hslope : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) direction point.val (data.boundaryUnitNormal.value point) < 0) :
    ∃ signs : ConnectedComponents (BoundaryPoint M) → HorizonSign,
      ∀ point : BoundaryPoint M,
        (data.conformalPerturbation direction hsmooth hnonnegative parameter hparameter.le).boundaryUnitNormal.nullExpansion
          (signs (ConnectedComponents.mk point)) point < 0 := by
  obtain ⟨signs, hsigns⟩ :=
    (data.boundarySurface.isComponentwiseMarginal_iff_exists_signs data data.boundaryUnitNormal).mp hboundary
  refine ⟨signs, fun point => ?_⟩
  exact data.conformalPerturbation_boundaryExpansion_neg direction hsmooth hnonnegative parameter hparameter
    (signs (ConnectedComponents.mk point)) point (le_of_eq (hsigns point)) (hslope point)

end

end JSPPenrose.SmoothInitialData
