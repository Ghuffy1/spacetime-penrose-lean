module

public import JSPPenrose.BoundaryChartVolume
public import JSPPenrose.BoundaryChartIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
A compactly supported smooth manifold scalar has a compact coordinate
extension in an original boundary chart. Its smoothness is within the
closed model half-space, including its normal face.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryPoint

noncomputable section

open Filter Function Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

def boundaryZeroExtension (center : BoundaryPoint M) (function : M → ℝ) : SpatialPoint → ℝ :=
  (extChartAt (𝓡∂ 3) center.val).target.indicator
    (function ∘ (extChartAt (𝓡∂ 3) center.val).symm)

theorem boundaryZeroExtension_on_target (center : BoundaryPoint M) (function : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target) :
    boundaryZeroExtension center function point =
      function ((extChartAt (𝓡∂ 3) center.val).symm point) :=
  indicator_of_mem hpoint _

theorem boundaryZeroExtension_on_source (center : BoundaryPoint M) (function : M → ℝ)
    {point : M} (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).source) :
    boundaryZeroExtension center function ((extChartAt (𝓡∂ 3) center.val) point) = function point := by
  rw [boundaryZeroExtension_on_target center function
    ((extChartAt (𝓡∂ 3) center.val).map_source hpoint),
    (extChartAt (𝓡∂ 3) center.val).left_inv hpoint]

theorem boundaryZeroExtension_support_subset (center : BoundaryPoint M) (function : M → ℝ) :
    support (boundaryZeroExtension center function) ⊆
      (extChartAt (𝓡∂ 3) center.val) '' tsupport function := by
  intro point hpoint
  by_cases htarget : point ∈ (extChartAt (𝓡∂ 3) center.val).target
  · refine ⟨(extChartAt (𝓡∂ 3) center.val).symm point, ?_,
      (extChartAt (𝓡∂ 3) center.val).right_inv htarget⟩
    apply subset_tsupport function
    intro hzero
    exact hpoint (by rw [boundaryZeroExtension_on_target center function htarget, hzero])
  · exact False.elim (hpoint (indicator_of_notMem htarget _))

theorem boundaryZeroExtension_tsupport_subset (center : BoundaryPoint M) (function : M → ℝ)
    (hcompact : HasCompactSupport function)
    (hsource : tsupport function ⊆ (extChartAt (𝓡∂ 3) center.val).source) :
    tsupport (boundaryZeroExtension center function) ⊆
      (extChartAt (𝓡∂ 3) center.val) '' tsupport function := by
  apply closure_minimal (boundaryZeroExtension_support_subset center function)
  exact (hcompact.image_of_continuousOn
    ((continuousOn_extChartAt center.val).mono hsource)).isClosed

theorem boundaryZeroExtension_hasCompactSupport (center : BoundaryPoint M) (function : M → ℝ)
    (hcompact : HasCompactSupport function)
    (hsource : tsupport function ⊆ (extChartAt (𝓡∂ 3) center.val).source) :
    HasCompactSupport (boundaryZeroExtension center function) :=
  HasCompactSupport.of_support_subset_isCompact
    (hcompact.image_of_continuousOn ((continuousOn_extChartAt center.val).mono hsource))
    (boundaryZeroExtension_support_subset center function)

theorem boundaryZeroExtension_tsupport_target (center : BoundaryPoint M) (function : M → ℝ)
    (hcompact : HasCompactSupport function)
    (hsource : tsupport function ⊆ (extChartAt (𝓡∂ 3) center.val).source) :
    tsupport (boundaryZeroExtension center function) ⊆
      (extChartAt (𝓡∂ 3) center.val).target := by
  intro point hpoint
  obtain ⟨original, horiginal, rfl⟩ :=
    boundaryZeroExtension_tsupport_subset center function hcompact hsource hpoint
  exact (extChartAt (𝓡∂ 3) center.val).map_source (hsource horiginal)

theorem boundaryZeroExtension_eventuallyEq_within (center : BoundaryPoint M) (function : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target) :
    boundaryZeroExtension center function =ᶠ[𝓝[range (𝓡∂ 3)] point]
      function ∘ (extChartAt (𝓡∂ 3) center.val).symm := by
  filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hpoint] with other hother
  exact boundaryZeroExtension_on_target center function hother

theorem boundaryZeroExtension_contDiffOn (center : BoundaryPoint M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hcompact : HasCompactSupport function)
    (hsource : tsupport function ⊆ (extChartAt (𝓡∂ 3) center.val).source) :
    ContDiffOn ℝ ∞ (boundaryZeroExtension center function) (range (𝓡∂ 3)) := by
  intro point hpoint
  by_cases htarget : point ∈ (extChartAt (𝓡∂ 3) center.val).target
  · have hcomposition : ContDiffWithinAt ℝ ∞
        (function ∘ (extChartAt (𝓡∂ 3) center.val).symm) (range (𝓡∂ 3)) point := by
      rw [← contMDiffWithinAt_iff_contDiffWithinAt]
      exact hfunction.contMDiffAt.comp_contMDiffWithinAt point
        (contMDiffWithinAt_extChartAt_symm_range center.val htarget)
    exact hcomposition.congr_of_eventuallyEq
      (boundaryZeroExtension_eventuallyEq_within center function htarget)
      (boundaryZeroExtension_on_target center function htarget)
  · have houtside : point ∉ tsupport (boundaryZeroExtension center function) :=
      fun hmember => htarget (boundaryZeroExtension_tsupport_target center function hcompact hsource hmember)
    have hzero : boundaryZeroExtension center function =ᶠ[𝓝 point] (fun _ => (0 : ℝ)) :=
      notMem_tsupport_iff_eventuallyEq.mp houtside
    exact ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : SpatialPoint => (0 : ℝ)) point).congr_of_eventuallyEq hzero).contDiffWithinAt

theorem boundaryZeroExtension_eventuallyEq_on_source (center : BoundaryPoint M)
    (function : M → ℝ) {point : M}
    (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).source) :
    (boundaryZeroExtension center function ∘ extChartAt (𝓡∂ 3) center.val) =ᶠ[𝓝 point] function := by
  filter_upwards [(isOpen_extChartAt_source center.val).mem_nhds hpoint] with other hother
  exact boundaryZeroExtension_on_source center function hother

theorem boundaryZeroExtension_withinDerivative (center : BoundaryPoint M)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    {point : SpatialPoint} (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target) :
    fderivWithin ℝ (boundaryZeroExtension center function) (range (𝓡∂ 3)) point =
      scalarDerivativeWithin center function point := by
  have hequal := boundaryZeroExtension_eventuallyEq_within center function hpoint
  rw [hequal.fderivWithin_eq (boundaryZeroExtension_on_target center function hpoint)]
  exact (hasFDerivWithinAt_scalar center function hfunction hpoint).fderivWithin
    ((𝓡∂ 3).uniqueDiffOn point (extChartAt_target_subset_range center.val hpoint))

end

end JSPPenrose.BoundaryPoint
