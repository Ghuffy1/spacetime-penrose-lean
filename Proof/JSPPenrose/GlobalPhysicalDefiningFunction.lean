module

public import JSPPenrose.BoundaryNeumannLift
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A smooth positive interior extension of the physical boundary defining function. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_positive_physical_defining_function (data : SmoothInitialData M)
    (endChart : AsymptoticEnd M) :
    ∃ function : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function ∧
      (∀ point, 0 ≤ function point) ∧
      (∀ point, function point = 0 ↔ point ∈ (𝓡∂ 3).boundary M) ∧
      (∀ point, (𝓡∂ 3).IsInteriorPoint point → 0 < function point) ∧
      ∀ point : BoundaryPoint M,
        0 < mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) := by
  letI : SigmaCompactSpace M := endChart.sigmaCompactSpace
  obtain ⟨height, hheight, _hcompact, hheightNonnegative, hheightZero, hheightDerivative⟩ :=
    data.exists_compact_boundary_defining_function
  have hopen : IsOpen ((𝓡∂ 3).interior M) :=
    (𝓡∂ 3).isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0)
  obtain ⟨positive, hsupport, hpositive, hpositiveNonnegative⟩ :=
    hopen.exists_contMDiff_support_eq (I := 𝓡∂ 3) (n := (⊤ : ℕ∞))
  have hpositiveZero (point : BoundaryPoint M) : positive point.val = 0 := by
    apply Function.notMem_support.mp
    rw [hsupport]
    exact (𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint point.val |>.mp point.property
  have hpositiveInterior (point : M) (hpoint : (𝓡∂ 3).IsInteriorPoint point) :
      0 < positive point := by
    apply lt_of_le_of_ne (hpositiveNonnegative point)
    apply Ne.symm
    exact Function.mem_support.mp (hsupport.symm ▸ hpoint)
  let function := fun point => height point + positive point
  have hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function := hheight.add hpositive
  have hnonnegative (point : M) : 0 ≤ function point :=
    add_nonneg (hheightNonnegative point) (hpositiveNonnegative point)
  have hzero (point : M) : function point = 0 ↔ point ∈ (𝓡∂ 3).boundary M := by
    constructor
    · intro hzero
      by_contra hnot
      have hinterior := ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint point).mpr hnot
      have hpositivePoint := hpositiveInterior point hinterior
      dsimp only [function] at hzero
      linarith [hheightNonnegative point]
    · intro hpoint
      dsimp only [function]
      rw [hheightZero ⟨point, hpoint⟩, hpositiveZero ⟨point, hpoint⟩, add_zero]
  refine ⟨function, hsmooth, hnonnegative, hzero, ?_, ?_⟩
  · intro point hpoint
    exact add_pos_of_nonneg_of_pos (hheightNonnegative point) (hpositiveInterior point hpoint)
  · intro point
    have hderivativeNonnegative := data.inwardDerivative_nonneg_at_global_minimum positive point
      (hpositive.mdifferentiableAt (by simp)) (by
        intro other _
        rw [hpositiveZero point]
        exact hpositiveNonnegative other)
    change 0 < mvfderiv (I := 𝓡∂ 3) (fun other => height other + positive other)
      point.val (data.boundaryUnitNormal.value point)
    rw [mvfderiv_fun_add (hheight.mdifferentiableAt (by simp)) (hpositive.mdifferentiableAt (by simp)),
      ContinuousLinearMap.add_apply]
    exact add_pos_of_pos_of_nonneg (hheightDerivative point) hderivativeNonnegative

end

end JSPPenrose.SmoothInitialData
