module

public import JSPPenrose.MetricGradient
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
Boundary-defining coordinates and their normalized metric gradients.
The height increases from the boundary into the original manifold.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace BoundaryPoint

def height (center : BoundaryPoint M) (point : M) : ℝ :=
  extChartAt (𝓡∂ 3) center.val point 0

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem height_nonneg (center : BoundaryPoint M) (point : M) :
    0 ≤ height center point :=
  (chartAt (EuclideanHalfSpace 3) center.val point).property

theorem height_eq_zero_iff (center : BoundaryPoint M) {point : M}
    (hpoint : point ∈ (chartAt (EuclideanHalfSpace 3) center.val).source) :
    height center point = 0 ↔ point ∈ (𝓡∂ 3).boundary M :=
  (boundary_iff_chart_zero center.val point hpoint).symm

theorem height_on_boundary (center point : BoundaryPoint M)
    (hpoint : point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source) :
    height center point.val = 0 :=
  (height_eq_zero_iff center hpoint).mpr point.property

theorem height_smoothAt (center : BoundaryPoint M) {point : M}
    (hpoint : point ∈ (chartAt (EuclideanHalfSpace 3) center.val).source) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (height center) point := by
  exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : SpatialIndex => ℝ) 0).contDiff.contMDiff.contMDiffAt.comp
    point (contMDiffAt_extChartAt' hpoint))

theorem height_derivative (center : BoundaryPoint M) {point : M}
    (hpoint : point ∈ (chartAt (EuclideanHalfSpace 3) center.val).source)
    (vector : SpatialTangent point) :
    mvfderiv (I := 𝓡∂ 3) (height center) point vector =
      (show SpatialPoint from
        mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) (extChartAt (𝓡∂ 3) center.val) point vector) 0 := by
  let projection := PiLp.proj (𝕜 := ℝ) 2 (fun _ : SpatialIndex => ℝ) 0
  have hcomposition := mvfderiv_comp_apply point
    (projection.differentiableAt.mdifferentiableAt)
    (mdifferentiableAt_extChartAt hpoint) vector
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hcomposition
  exact hcomposition

theorem height_regular (center : BoundaryPoint M) {point : M}
    (hpoint : point ∈ (chartAt (EuclideanHalfSpace 3) center.val).source) :
    mvfderiv (I := 𝓡∂ 3) (height center) point ≠ 0 := by
  let chart := extChartAt (𝓡∂ 3) center.val
  let vector := (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart point).inverse
    (spatialDirection 0)
  have hinvertible := isInvertible_mfderiv_extChartAt (I := 𝓡∂ 3) (x := center.val)
    (by simpa only [extChartAt_source] using hpoint)
  have hvector : mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart point vector = spatialDirection 0 :=
    hinvertible.self_apply_inverse _
  intro hzero
  have hvalue := height_derivative center hpoint vector
  rw [hzero, zero_apply, hvector] at hvalue
  norm_num [spatialDirection] at hvalue

theorem height_locally_zero (center point : BoundaryPoint M)
    (hpoint : point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source) :
    ∀ᶠ other in 𝓝 point, height center other.val = 0 := by
  filter_upwards [((chartAt (EuclideanHalfSpace 3) center.val).open_source.preimage
    continuous_subtype_val).mem_nhds hpoint] with other hother
  exact height_on_boundary center other hother

theorem height_derivative_nonneg_of_inward (first second point : BoundaryPoint M)
    (hfirst : point.val ∈ (chartAt (EuclideanHalfSpace 3) first.val).source)
    (hsecond : point.val ∈ (chartAt (EuclideanHalfSpace 3) second.val).source)
    (vector : SpatialTangent point.val)
    (hinward : 0 ≤ mvfderiv (I := 𝓡∂ 3) (height first) point.val vector) :
    0 ≤ mvfderiv (I := 𝓡∂ 3) (height second) point.val vector := by
  let chart := extChartAt (𝓡∂ 3) first.val
  let coordinate := chart point.val
  let direction : SpatialPoint := mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart point.val vector
  let function := height second ∘ chart.symm
  have hsource : point.val ∈ chart.source := by
    simpa only [chart, extChartAt_source] using hfirst
  have htarget : coordinate ∈ chart.target := chart.map_source hsource
  have hinverse : chart.symm coordinate = point.val := chart.left_inv hsource
  have hheight : function coordinate = 0 := by
    dsimp [function]
    rw [hinverse]
    exact height_on_boundary second point hsecond
  have hminimum : IsLocalMinOn function (range (𝓡∂ 3)) coordinate := by
    apply Filter.Eventually.of_forall
    intro other
    rw [hheight]
    exact height_nonneg second (chart.symm other)
  have hcone : direction ∈ posTangentConeAt (range (𝓡∂ 3)) coordinate := by
    apply mem_posTangentConeAt_of_frequently_mem
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    apply (ht.mono ?_).frequently
    intro t ht
    rw [show range (𝓡∂ 3) = {x : SpatialPoint | 0 ≤ x 0} from range_euclideanHalfSpace 3]
    change 0 ≤ coordinate 0 + t * direction 0
    have hzero : coordinate 0 = 0 := height_on_boundary first point hfirst
    have hnonneg : 0 ≤ direction 0 := by
      rwa [height_derivative first hfirst] at hinward
    rw [hzero, zero_add]
    exact mul_nonneg ht.le hnonneg
  have houter : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (height second)
      (chart.symm coordinate) := by
    rw [hinverse]
    exact (height_smoothAt second hsecond).mdifferentiableAt (by simp)
  have hinner := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ 3) htarget
  have hfunction : DifferentiableWithinAt ℝ function (range (𝓡∂ 3)) coordinate :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.mp
      (houter.comp_mdifferentiableWithinAt coordinate hinner)
  have hunique : UniqueMDiffWithinAt 𝓘(ℝ, SpatialPoint) (range (𝓡∂ 3)) coordinate := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact (𝓡∂ 3).uniqueDiffOn coordinate (extChartAt_target_subset_range first.val htarget)
  have hchain := mvfderiv_comp_mfderivWithin coordinate houter hinner hunique
  have hvalue := congrArg (fun derivative => derivative direction) hchain
  rw [mvfderivWithin_eq_fderivWithin] at hvalue
  have hinverseDerivative := congrArg (fun derivative => derivative vector)
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡∂ 3) hsource)
  change (mfderivWithin 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) chart.symm (range (𝓡∂ 3)) coordinate)
    direction = vector at hinverseDerivative
  change fderivWithin ℝ function (range (𝓡∂ 3)) coordinate direction =
    mvfderiv (I := 𝓡∂ 3) (height second) (chart.symm coordinate)
      ((mfderivWithin 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) chart.symm (range (𝓡∂ 3)) coordinate)
        direction) at hvalue
  rw [hinverseDerivative, hinverse] at hvalue
  rw [← hvalue]
  exact hminimum.hasFDerivWithinAt_nonneg hfunction.hasFDerivWithinAt hcone

theorem height_derivative_nonneg_iff (first second point : BoundaryPoint M)
    (hfirst : point.val ∈ (chartAt (EuclideanHalfSpace 3) first.val).source)
    (hsecond : point.val ∈ (chartAt (EuclideanHalfSpace 3) second.val).source)
    (vector : SpatialTangent point.val) :
    0 ≤ mvfderiv (I := 𝓡∂ 3) (height first) point.val vector ↔
      0 ≤ mvfderiv (I := 𝓡∂ 3) (height second) point.val vector :=
  ⟨height_derivative_nonneg_of_inward first second point hfirst hsecond vector,
    height_derivative_nonneg_of_inward second first point hsecond hfirst vector⟩

theorem height_derivative_pos_iff (first second point : BoundaryPoint M)
    (hfirst : point.val ∈ (chartAt (EuclideanHalfSpace 3) first.val).source)
    (hsecond : point.val ∈ (chartAt (EuclideanHalfSpace 3) second.val).source)
    (vector : SpatialTangent point.val) :
    0 < mvfderiv (I := 𝓡∂ 3) (height first) point.val vector ↔
      0 < mvfderiv (I := 𝓡∂ 3) (height second) point.val vector := by
  have hnegative := height_derivative_nonneg_iff first second point hfirst hsecond (-vector)
  simpa only [map_neg, neg_nonneg, not_le] using not_congr hnegative

end BoundaryPoint

namespace SmoothInitialData

def boundaryNormalExtension (data : SmoothInitialData M) (center : BoundaryPoint M) :
    SpatialVectorField M :=
  data.unitGradient (BoundaryPoint.height center)

theorem boundaryNormalExtension_smoothAt (data : SmoothInitialData M)
    (center : BoundaryPoint M) {point : M}
    (hpoint : point ∈ (chartAt (EuclideanHalfSpace 3) center.val).source) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (data.boundaryNormalExtension center x)) point :=
  data.unitGradient_smooth (BoundaryPoint.height_smoothAt center hpoint)
    (BoundaryPoint.height_regular center hpoint)

theorem boundaryNormalExtension_isUnitNormalAt (data : SmoothInitialData M)
    (center point : BoundaryPoint M)
    (hpoint : point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source) :
    data.boundarySurface.embedded.IsUnitNormalAt data point
      (data.boundaryNormalExtension center point.val) :=
  data.unitGradient_isUnitNormalAt data.boundarySurface.embedded point
    (BoundaryPoint.height_smoothAt center hpoint) (BoundaryPoint.height_regular center hpoint)
    (by
      change ∀ᶠ other in 𝓝 point, BoundaryPoint.height center other.val =
        BoundaryPoint.height center point.val
      rw [BoundaryPoint.height_on_boundary center point hpoint]
      exact BoundaryPoint.height_locally_zero center point hpoint)

theorem boundaryNormalExtension_height_pos (data : SmoothInitialData M)
    (center : BoundaryPoint M) {point : M}
    (hpoint : point ∈ (chartAt (EuclideanHalfSpace 3) center.val).source) :
    0 < mvfderiv (I := 𝓡∂ 3) (BoundaryPoint.height center) point
      (data.boundaryNormalExtension center point) :=
  data.unitGradient_derivative_pos (BoundaryPoint.height_regular center hpoint)

end SmoothInitialData

end

end JSPPenrose
