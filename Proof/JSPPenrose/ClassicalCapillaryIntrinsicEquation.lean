import JSPPenrose.CapillaryClassicalRepresentative

/-! Evaluating the classical chart equation gives the intrinsic capillary trace. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ChartComparison
open Set Manifold CoupledWarp
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem classical_capillary_intrinsic_equation (data : SmoothInitialData M)
    {D : Set M} {Z F : M → ℝ} {n ν τ : ℝ} (hn : 0 < n)
    (eqF : ClassicalCapillaryFirstOn data D Z F n ν τ) {p : M}
    (hp : p ∈ interior D) (physical : (𝓡∂ 3).IsInteriorPoint p)
    (reg : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F p) :
    CapillaryTrace.traceValue data Z F n hn p + ν * data.laplacian F p = τ * F p := by
  let chart := interiorSmoothCoordinateChart p
  let x := chart.chart p
  have src : p ∈ chart.chart.source := mem_interiorSmoothCoordinateChart_source physical
  have target : x ∈ chart.chart.target := chart.chart.map_source src
  have inv : chart.chart.symm x = p := chart.chart.left_inv src
  have reg' : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (chart.chart.symm x) := inv ▸ reg
  let base := chart.metricInCoordinates data
  let f := F ∘ chart.chart.symm
  let canonical := fun y => profileHeight n hn (Z (chart.chart.symm y),
    positiveMatrixFrame ((base y)⁻¹) (gradient f y))
  obtain ⟨height,fields⟩ := eqF chart
  obtain ⟨_,implicit,pde⟩ := fields x target (inv ▸ hp)
  have canonicalEq := profileHeight_equation n hn
    (Z (chart.chart.symm x), positiveMatrixFrame ((base x)⁻¹) (gradient f x))
  rw [frame_coordinate_norm_sq base f (chart.metricInCoordinates_posDef data target)] at canonicalEq
  have same : height x = canonical x :=
    (heightResidual_strictMono (profileLapse n) (fun t => (profileLapse_pos n t).le)
      (profileLapse_monotone hn.le) (coordinateSquaredSlope_nonneg base f
        (chart.metricInCoordinates_posDef data target))).injective (implicit.trans canonicalEq.symm)
  have weight : coordinateFluxWeight base (profileLapse n) height f x =
      coordinateFluxWeight base (profileLapse n) canonical f x := by
    simp only [coordinateFluxWeight,same]
  have principal : coordinateCoupledPrincipal base (profileLapse n) height f x =
      coordinateCoupledPrincipal base (profileLapse n) canonical f x := by
    simp only [coordinateCoupledPrincipal,weight,same]
  change (∑ i, ∑ j, coordinateCoupledPrincipal base (profileLapse n) height f x i j *
      (chart.tensorInCoordinates data x i j + coordinateFluxWeight base (profileLapse n) height f x *
        coordinateHessian base f x i j)) + ν * (∑ i, ∑ j, (base x)⁻¹ i j * coordinateHessian base f x i j) =
      τ * f x at pde
  rw [principal,weight] at pde
  rw [← inv,chart.capillary_trace_eq_chart data Z F n hn target reg',
    chart.laplacian_eq_coordinates_of_contMDiffAt_two data F target reg']
  exact pde

end JSPPenrose.ChartComparison
