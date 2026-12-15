module

public import JSPPenrose.ScalarEquationLimit
public import JSPPenrose.ScalarC2Compactness

/-!
Convergence of scalar derivatives in a boundary chart implies
convergence of the intrinsic differentials at the corresponding point.
The region may be a compact convex subset of the chart's half-space.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryPoint

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem scalarDerivativeWithin_eq_fderivWithin (center : BoundaryPoint M)
    (function : M → ℝ) {point : SpatialPoint}
    (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target)
    (hdifferentiable : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function
      ((extChartAt (𝓡∂ 3) center.val).symm point))
    {region : Set SpatialPoint} (hregion : region ⊆ range (𝓡∂ 3))
    (hunique : UniqueDiffWithinAt ℝ region point) :
    scalarDerivativeWithin center function point =
      fderivWithin ℝ (function ∘ (extChartAt (𝓡∂ 3) center.val).symm) region point := by
  exact ((hasFDerivWithinAt_scalar_of_mdifferentiableAt center function hpoint hdifferentiable).mono
    hregion).fderivWithin hunique |>.symm

theorem intrinsicDifferential_eq_coordinateComposition (center : BoundaryPoint M)
    (function : M → ℝ) {point : SpatialPoint}
    (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target)
    (hdifferentiable : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function
      ((extChartAt (𝓡∂ 3) center.val).symm point))
    {region : Set SpatialPoint} (hregion : region ⊆ range (𝓡∂ 3))
    (hunique : UniqueDiffWithinAt ℝ region point) :
    mvfderiv (I := 𝓡∂ 3) function ((extChartAt (𝓡∂ 3) center.val).symm point) =
      (fderivWithin ℝ (function ∘ (extChartAt (𝓡∂ 3) center.val).symm) region point).comp
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) (extChartAt (𝓡∂ 3) center.val)
          ((extChartAt (𝓡∂ 3) center.val).symm point)) := by
  ext vector
  have hidentity := scalarDerivativeWithin_chart_vector center function hpoint vector
  rw [scalarDerivativeWithin_eq_fderivWithin center function hpoint hdifferentiable hregion hunique] at hidentity
  exact hidentity.symm

theorem intrinsicDifferential_tendsto_of_coordinate_tendsto (center : BoundaryPoint M)
    (data : SmoothInitialData M) (sequence : ℕ → M → ℝ) (limit : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target)
    (hsequence : ∀ index, MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (sequence index)
      ((extChartAt (𝓡∂ 3) center.val).symm point))
    (hlimit : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) limit ((extChartAt (𝓡∂ 3) center.val).symm point))
    {region : Set SpatialPoint} (hregion : region ⊆ range (𝓡∂ 3))
    (hunique : UniqueDiffWithinAt ℝ region point)
    (hderivative : Tendsto (fun index =>
        fderivWithin ℝ (sequence index ∘ (extChartAt (𝓡∂ 3) center.val).symm) region point) atTop
      (𝓝 (fderivWithin ℝ (limit ∘ (extChartAt (𝓡∂ 3) center.val).symm) region point))) :
    Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence index)
        ((extChartAt (𝓡∂ 3) center.val).symm point)) atTop
      (𝓝 (mvfderiv (I := 𝓡∂ 3) limit ((extChartAt (𝓡∂ 3) center.val).symm point))) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let chartDerivative := mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) (extChartAt (𝓡∂ 3) center.val)
    ((extChartAt (𝓡∂ 3) center.val).symm point)
  have hcontinuous : Continuous (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative.comp chartDerivative) :=
    continuous_id.clm_comp continuous_const
  have h := hcontinuous.continuousAt.tendsto.comp hderivative
  have hsequenceEq : (fun index => mvfderiv (I := 𝓡∂ 3) (sequence index)
      ((extChartAt (𝓡∂ 3) center.val).symm point)) =
      (fun index => (fderivWithin ℝ (sequence index ∘ (extChartAt (𝓡∂ 3) center.val).symm)
        region point).comp chartDerivative) := by
    funext index
    exact intrinsicDifferential_eq_coordinateComposition center (sequence index) hpoint
      (hsequence index) hregion hunique
  rw [hsequenceEq, intrinsicDifferential_eq_coordinateComposition center limit hpoint hlimit hregion hunique]
  exact h

end

end JSPPenrose.BoundaryPoint
