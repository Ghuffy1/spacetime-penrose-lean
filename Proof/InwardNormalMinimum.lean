import JSPPenrose.BoundaryScalarDerivative

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.OriginalHalfPatch
open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem derivative_inward_nonnegative_at_local_minimum (bp : BoundaryPoint M)
    (data : SmoothInitialData M) (f : M → ℝ) (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) f bp.val)
    (hm : IsLocalMin f bp.val) :
    0 ≤ mvfderiv (I := 𝓡∂ 3) f bp.val (data.boundaryUnitNormal.value bp) := by
  let c := extChartAt (𝓡∂ 3) bp.val
  let x := c bp.val
  have hs : bp.val ∈ c.source := mem_extChartAt_source bp.val
  have hx : x ∈ c.target := c.map_source hs
  have hinv : c.symm x = bp.val := c.left_inv hs
  have hd := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ 3) hx
  have hfd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) f (c.symm x) := hinv.symm ▸ hf
  have hcomp := mvfderiv_comp_mfderivWithin x hfd hd
    ((𝓡∂ 3).uniqueMDiffOn x (extChartAt_target_subset_range bp.val hx))
  rw [mvfderivWithin_eq_fderivWithin] at hcomp
  have hclass : HasFDerivWithinAt (f ∘ c.symm) (BoundaryPoint.scalarDerivativeWithin bp f x) (range (𝓡∂ 3)) x := by
    have h := (hfd.comp_mdifferentiableWithinAt x hd).differentiableWithinAt.hasFDerivWithinAt
    rwa [show fderivWithin ℝ (f ∘ c.symm) (range (𝓡∂ 3)) x = BoundaryPoint.scalarDerivativeWithin bp f x from hcomp] at h
  have hlocal : IsLocalMinOn (f ∘ c.symm) (range (𝓡∂ 3)) x := by
    have he : ∀ᶠ y in 𝓝 (c.symm x), f (c.symm x) ≤ f y := hinv.symm ▸ hm
    exact hd.continuousWithinAt.tendsto.eventually he
  have hcone := BoundaryModel.inward_mem_posTangentConeAt (extChartAt_target_subset_range bp.val hx)
    (BoundaryPoint.normalCoordinates_height_pos bp data).le
  rw [← BoundaryPoint.scalarDerivativeWithin_normal bp data f]
  exact hlocal.hasFDerivWithinAt_nonneg hclass hcone

end JSPPenrose.OriginalHalfPatch

