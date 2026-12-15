module

public import JSPPenrose.BoundaryNormal
public import JSPPenrose.HalfSpaceExtrema

/-!
The derivative of a scalar function in boundary coordinates is taken
within the model half-space. The chart and inverse-chart derivatives
identify its action with the intrinsic scalar derivative.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryPoint

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def inverseDifferentialWithin (center : BoundaryPoint M) (point : SpatialPoint) :
    SpatialPoint →L[ℝ] SpatialTangent ((extChartAt (𝓡∂ 3) center.val).symm point) :=
  mfderivWithin 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) (extChartAt (𝓡∂ 3) center.val).symm
    (range (𝓡∂ 3)) point

def scalarDerivativeWithin (center : BoundaryPoint M) (function : M → ℝ)
    (point : SpatialPoint) : SpatialPoint →L[ℝ] ℝ :=
  (mvfderiv (I := 𝓡∂ 3) function ((extChartAt (𝓡∂ 3) center.val).symm point)).comp
    (inverseDifferentialWithin center point)

theorem inverseDifferentialWithin_comp (center : BoundaryPoint M) {point : SpatialPoint}
    (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target)
    (vector : SpatialTangent ((extChartAt (𝓡∂ 3) center.val).symm point)) :
    inverseDifferentialWithin center point
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) (extChartAt (𝓡∂ 3) center.val)
          ((extChartAt (𝓡∂ 3) center.val).symm point) vector) = vector := by
  exact congrArg (fun derivative => derivative vector)
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hpoint)

theorem hasFDerivWithinAt_scalar (center : BoundaryPoint M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    {point : SpatialPoint} (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target) :
    HasFDerivWithinAt (function ∘ (extChartAt (𝓡∂ 3) center.val).symm)
      (scalarDerivativeWithin center function point) (range (𝓡∂ 3)) point := by
  have hinverse := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ 3) hpoint
  have hfunction := hsmooth.mdifferentiableAt (by simp)
    (x := (extChartAt (𝓡∂ 3) center.val).symm point)
  have hcomposition := mvfderiv_comp_mfderivWithin point hfunction hinverse
    ((𝓡∂ 3).uniqueMDiffOn point (extChartAt_target_subset_range center.val hpoint))
  have hdifferentiable := (hfunction.comp_mdifferentiableWithinAt point hinverse).differentiableWithinAt
  have hderivative : fderivWithin ℝ (function ∘ (extChartAt (𝓡∂ 3) center.val).symm)
      (range (𝓡∂ 3)) point = scalarDerivativeWithin center function point := by
    rw [mvfderivWithin_eq_fderivWithin] at hcomposition
    exact hcomposition
  rw [← hderivative]
  exact hdifferentiable.hasFDerivWithinAt

theorem hasFDerivWithinAt_scalar_on_subset (center : BoundaryPoint M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    {point : SpatialPoint} (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target)
    {region : Set SpatialPoint} (hregion : region ⊆ range (𝓡∂ 3)) :
    HasFDerivWithinAt (function ∘ (extChartAt (𝓡∂ 3) center.val).symm)
      (scalarDerivativeWithin center function point) region point :=
  (hasFDerivWithinAt_scalar center function hsmooth hpoint).mono hregion

theorem scalarDerivativeWithin_chart_vector (center : BoundaryPoint M) (function : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target)
    (vector : SpatialTangent ((extChartAt (𝓡∂ 3) center.val).symm point)) :
    scalarDerivativeWithin center function point
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) (extChartAt (𝓡∂ 3) center.val)
          ((extChartAt (𝓡∂ 3) center.val).symm point) vector) =
      mvfderiv (I := 𝓡∂ 3) function ((extChartAt (𝓡∂ 3) center.val).symm point) vector := by
  rw [scalarDerivativeWithin, ContinuousLinearMap.comp_apply,
    inverseDifferentialWithin_comp center hpoint]

def normalCoordinates (center : BoundaryPoint M) (data : SmoothInitialData M) : SpatialPoint :=
  mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) (extChartAt (𝓡∂ 3) center.val) center.val
    (data.boundaryUnitNormal.value center)

theorem normalCoordinates_height_pos (center : BoundaryPoint M) (data : SmoothInitialData M) :
    0 < normalCoordinates center data 0 := by
  have hsource := _root_.mem_chart_source (EuclideanHalfSpace 3) center.val
  have hpositive := data.boundaryUnitNormal_height_pos center center hsource
  rw [height_derivative center hsource] at hpositive
  exact hpositive

theorem scalarDerivativeWithin_normal (center : BoundaryPoint M) (data : SmoothInitialData M)
    (function : M → ℝ) :
    scalarDerivativeWithin center function ((extChartAt (𝓡∂ 3) center.val) center.val)
        (normalCoordinates center data) =
      mvfderiv (I := 𝓡∂ 3) function center.val (data.boundaryUnitNormal.value center) := by
  have hsource := mem_extChartAt_source (I := 𝓡∂ 3) center.val
  have hinverse := congrArg (fun derivative => derivative (data.boundaryUnitNormal.value center))
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡∂ 3) hsource)
  change (mfderivWithin 𝓘(ℝ, SpatialPoint) (𝓡∂ 3)
    (extChartAt (𝓡∂ 3) center.val).symm (range (𝓡∂ 3))
    ((extChartAt (𝓡∂ 3) center.val) center.val))
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) (extChartAt (𝓡∂ 3) center.val)
        center.val (data.boundaryUnitNormal.value center)) = data.boundaryUnitNormal.value center
    at hinverse
  calc
    _ = mvfderiv (I := 𝓡∂ 3) function
        ((extChartAt (𝓡∂ 3) center.val).symm ((extChartAt (𝓡∂ 3) center.val) center.val))
        (data.boundaryUnitNormal.value center) :=
      congrArg (fun vector => mvfderiv (I := 𝓡∂ 3) function
        ((extChartAt (𝓡∂ 3) center.val).symm ((extChartAt (𝓡∂ 3) center.val) center.val)) vector)
        hinverse
    _ = _ := congrArg (fun base =>
      mvfderiv (I := 𝓡∂ 3) function base (data.boundaryUnitNormal.value center))
        ((extChartAt (𝓡∂ 3) center.val).left_inv hsource)

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem scalar_isLocalMaxOn (center : BoundaryPoint M) (function : M → ℝ)
    (hmaximum : ∀ point, function point ≤ function center.val) :
    IsLocalMaxOn (function ∘ (extChartAt (𝓡∂ 3) center.val).symm) (range (𝓡∂ 3))
      ((extChartAt (𝓡∂ 3) center.val) center.val) := by
  have hsource := mem_extChartAt_source (I := 𝓡∂ 3) center.val
  change ∀ᶠ other in 𝓝[range (𝓡∂ 3)] ((extChartAt (𝓡∂ 3) center.val) center.val),
    function ((extChartAt (𝓡∂ 3) center.val).symm other) ≤
      function ((extChartAt (𝓡∂ 3) center.val).symm
        ((extChartAt (𝓡∂ 3) center.val) center.val))
  rw [(extChartAt (𝓡∂ 3) center.val).left_inv hsource]
  exact Filter.Eventually.of_forall fun other => hmaximum _

theorem scalarDerivativeWithin_eq_zero_of_neumann_maximum
    (center : BoundaryPoint M) (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hmaximum : ∀ point, function point ≤ function center.val)
    (hneumann : mvfderiv (I := 𝓡∂ 3) function center.val
      (data.boundaryUnitNormal.value center) = 0) :
    scalarDerivativeWithin center function ((extChartAt (𝓡∂ 3) center.val) center.val) = 0 := by
  have htarget := (extChartAt (𝓡∂ 3) center.val).map_source
    (mem_extChartAt_source (I := 𝓡∂ 3) center.val)
  exact BoundaryModel.derivative_eq_zero_of_neumann_maximum
    (extChartAt_target_subset_range center.val htarget)
    (hasFDerivWithinAt_scalar center function hsmooth htarget)
    (scalar_isLocalMaxOn center function hmaximum)
    (normalCoordinates_height_pos center data)
    ((scalarDerivativeWithin_normal center data function).trans hneumann)

end

end JSPPenrose.BoundaryPoint
