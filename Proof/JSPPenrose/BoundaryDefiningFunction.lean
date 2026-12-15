module

public import JSPPenrose.RegularizedComparison
public import JSPPenrose.BoundaryGlobalExtension

/-!
A nonnegative smooth function, supported near the compact boundary,
that vanishes on the boundary and has strictly positive inward normal
derivative there. A finite collection of boundary chart heights gives
the construction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem mvfderiv_finset_sum {ι : Type*} (indices : Finset ι) (functions : ι → M → ℝ)
    (point : M) (hsmooth : ∀ i ∈ indices, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (functions i)) :
    mvfderiv (I := 𝓡∂ 3) (fun x => ∑ i ∈ indices, functions i x) point =
      ∑ i ∈ indices, mvfderiv (I := 𝓡∂ 3) (functions i) point := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mvfderiv_const]
  | @insert i indices hi inductionHypothesis =>
    simp only [Finset.mem_insert] at hsmooth
    simp only [Finset.sum_insert hi]
    rw [mvfderiv_fun_add ((hsmooth i (Or.inl rfl)).mdifferentiableAt (by simp))
      ((ContMDiff.sum (fun j hj => hsmooth j (Or.inr hj))).mdifferentiableAt (by simp))]
    rw [inductionHypothesis (fun j hj => hsmooth j (Or.inr hj))]

def boundaryHeightBump (center : BoundaryPoint M)
    (bump : SmoothBumpFunction (𝓡∂ 3) center.val) (point : M) : ℝ :=
  bump point * BoundaryPoint.height center point

theorem boundaryHeightBump_smooth [T2Space M] (center : BoundaryPoint M)
    (bump : SmoothBumpFunction (𝓡∂ 3) center.val) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (boundaryHeightBump center bump) := by
  apply bump.contMDiff_smul
  intro point hpoint
  exact (BoundaryPoint.height_smoothAt center hpoint).contMDiffWithinAt

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem boundaryHeightBump_nonnegative (center : BoundaryPoint M)
    (bump : SmoothBumpFunction (𝓡∂ 3) center.val) (point : M) :
    0 ≤ boundaryHeightBump center bump point :=
  mul_nonneg bump.nonneg (BoundaryPoint.height_nonneg center point)

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem boundaryHeightBump_compact [T2Space M] (center : BoundaryPoint M)
    (bump : SmoothBumpFunction (𝓡∂ 3) center.val) :
    HasCompactSupport (boundaryHeightBump center bump) := by
  exact bump.hasCompactSupport.mul_right

theorem boundaryHeightBump_boundary (center : BoundaryPoint M)
    (bump : SmoothBumpFunction (𝓡∂ 3) center.val) (point : BoundaryPoint M) :
    boundaryHeightBump center bump point.val = 0 := by
  by_cases hzero : bump point.val = 0
  · simp only [boundaryHeightBump, hzero, zero_mul]
  · have hsource := bump.support_subset_source hzero
    rw [boundaryHeightBump, BoundaryPoint.height_on_boundary center point hsource, mul_zero]

namespace SmoothInitialData

theorem boundaryHeightBump_inward_nonnegative [T2Space M] (data : SmoothInitialData M)
    (center : BoundaryPoint M) (bump : SmoothBumpFunction (𝓡∂ 3) center.val)
    (point : BoundaryPoint M) :
    0 ≤ mvfderiv (I := 𝓡∂ 3) (boundaryHeightBump center bump) point.val
      (data.boundaryUnitNormal.value point) := by
  apply data.inwardDerivative_nonneg_at_global_minimum _ point
    ((boundaryHeightBump_smooth center bump).mdifferentiableAt (by simp))
  intro other _
  rw [boundaryHeightBump_boundary center bump point]
  exact boundaryHeightBump_nonnegative center bump other

theorem boundaryHeightBump_inward_positive [T2Space M] (data : SmoothInitialData M)
    (center : BoundaryPoint M) (bump : SmoothBumpFunction (𝓡∂ 3) center.val)
    (point : BoundaryPoint M) (hpositive : 0 < bump point.val) :
    0 < mvfderiv (I := 𝓡∂ 3) (boundaryHeightBump center bump) point.val
      (data.boundaryUnitNormal.value point) := by
  have hsource := bump.support_subset_source hpositive.ne'
  have hheight := (BoundaryPoint.height_smoothAt center hsource).mdifferentiableAt (by simp)
  unfold boundaryHeightBump
  rw [mvfderiv_fun_mul (bump.contMDiffAt.mdifferentiableAt (by simp)) hheight]
  simp only [add_apply, smul_apply, smul_eq_mul,
    BoundaryPoint.height_on_boundary center point hsource, zero_mul, add_zero]
  exact mul_pos hpositive (data.boundaryUnitNormal_height_pos center point hsource)

theorem exists_compact_boundary_defining_function [T2Space M] (data : SmoothInitialData M) :
    ∃ function : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function ∧
      HasCompactSupport function ∧ (∀ point, 0 ≤ function point) ∧
      (∀ point : BoundaryPoint M, function point.val = 0) ∧
      ∀ point : BoundaryPoint M, 0 < mvfderiv (I := 𝓡∂ 3) function point.val
        (data.boundaryUnitNormal.value point) := by
  classical
  let bumps : ∀ point : BoundaryPoint M, SmoothBumpFunction (𝓡∂ 3) point.val :=
    fun _ => Classical.choice inferInstance
  obtain ⟨indices, hcover⟩ := data.compact_boundary.elim_finite_subcover
    (fun center : BoundaryPoint M => Function.support (bumps center))
    (fun center => (bumps center).isOpen_support) (by
      intro point hpoint
      exact mem_iUnion.mpr ⟨⟨point, hpoint⟩, (bumps ⟨point, hpoint⟩).c_mem_support⟩)
  let functions : BoundaryPoint M → M → ℝ := fun center => boundaryHeightBump center (bumps center)
  let function : M → ℝ := fun point => ∑ center ∈ indices, functions center point
  have hsmooth (center : BoundaryPoint M) : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (functions center) :=
    boundaryHeightBump_smooth center (bumps center)
  refine ⟨function, ContMDiff.sum (fun center _ => hsmooth center), ?_, ?_, ?_, ?_⟩
  · have hcompact := HasCompactSupport.finset_sum (s := indices)
      (fun center _ => boundaryHeightBump_compact center (bumps center))
    have hequal : function = ∑ center ∈ indices, functions center := by
      funext point
      exact (Finset.sum_apply point indices functions).symm
    rw [hequal]
    exact hcompact
  · intro point
    exact Finset.sum_nonneg (fun center _ => boundaryHeightBump_nonnegative center (bumps center) point)
  · intro point
    exact Finset.sum_eq_zero (fun center _ => boundaryHeightBump_boundary center (bumps center) point)
  · intro point
    change 0 < mvfderiv (I := 𝓡∂ 3) (fun x => ∑ center ∈ indices, functions center x) point.val
      (data.boundaryUnitNormal.value point)
    rw [mvfderiv_finset_sum indices functions point.val (fun center _ => hsmooth center)]
    simp only [sum_apply]
    apply Finset.sum_pos'
    · intro center _
      exact data.boundaryHeightBump_inward_nonnegative center (bumps center) point
    · obtain ⟨center, hcenter, hbump⟩ := mem_iUnion₂.mp (hcover point.property)
      refine ⟨center, hcenter, data.boundaryHeightBump_inward_positive center (bumps center) point ?_⟩
      exact lt_of_le_of_ne (bumps center).nonneg (Ne.symm hbump)

end SmoothInitialData

end

end JSPPenrose
