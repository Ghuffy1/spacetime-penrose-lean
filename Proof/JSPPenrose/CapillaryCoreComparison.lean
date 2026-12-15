module

public import JSPPenrose.ProfileLocalComparison
public import JSPPenrose.CapillaryTraceCoordinates

/-! Compact-domain comparison from fixed-profile residual and boundary bounds. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CapillaryTrace

noncomputable section

open Bundle Filter Manifold Set
open CoupledWarp
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem profile_residual_comparison_on_compact_domain
    (data : SmoothInitialData M) (region : Set M) (hcompact : IsCompact region)
    (first second prescribed : M → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (viscosity capillarity : ℝ) (hviscosity : 0 ≤ viscosity) (hcapillarity : 0 < capillarity)
    (bound : ℝ)
    (hfirst : ContinuousOn first region) (hsecond : ContinuousOn second region)
    (hfirstC2 : ∀ point ∈ interior region ∩ (𝓡∂ 3).interior M,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 first point)
    (hsecondC2 : ∀ point ∈ interior region ∩ (𝓡∂ 3).interior M,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 second point)
    (hboundary : ∀ point ∈ region,
      (point ∉ interior region ∨ (𝓡∂ 3).IsBoundaryPoint point) → first point - second point ≤ bound)
    (hfirstEquation : ∀ point ∈ interior region ∩ (𝓡∂ 3).interior M,
      capillarity * first point - capillarity * bound ≤
      traceValue data prescribed first scale hscale point + viscosity * data.laplacian first point)
    (hsecondEquation : ∀ point ∈ interior region ∩ (𝓡∂ 3).interior M,
      traceValue data prescribed second scale hscale point + viscosity * data.laplacian second point ≤
        capillarity * second point) :
    ∀ point ∈ region, first point - second point ≤ bound := by
  intro point hpoint
  by_contra hnot
  let difference := fun other => first other - second other
  obtain ⟨maximum, hmaximumRegion, hmaximum⟩ := hcompact.exists_isMaxOn
    ⟨point, hpoint⟩ (hfirst.sub hsecond)
  have hexcess : bound < difference maximum :=
    (lt_of_not_ge hnot).trans_le (isMaxOn_iff.mp hmaximum point hpoint)
  have hmaximumInterior : maximum ∈ interior region := by
    by_contra houtside
    exact (not_le_of_gt hexcess)
      (hboundary maximum hmaximumRegion (Or.inl houtside))
  have hphysicalInterior : (𝓡∂ 3).IsInteriorPoint maximum := by
    rcases (𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint maximum with hinterior | hphysical
    · exact hinterior
    · exact False.elim ((not_le_of_gt hexcess)
        (hboundary maximum hmaximumRegion (Or.inr hphysical)))
  have hlocal : IsLocalMax difference maximum :=
    hmaximum.isLocalMax (mem_of_superset (isOpen_interior.mem_nhds hmaximumInterior) interior_subset)
  let chart := interiorSmoothCoordinateChart maximum
  let coordinate := chart.chart maximum
  have hsource : maximum ∈ chart.chart.source := mem_interiorSmoothCoordinateChart_source hphysicalInterior
  have htarget : coordinate ∈ chart.chart.target := chart.chart.map_source hsource
  have hleft : chart.chart.symm coordinate = maximum := chart.chart.left_inv hsource
  have hfirstAt := hfirstC2 maximum ⟨hmaximumInterior, hphysicalInterior⟩
  have hsecondAt := hsecondC2 maximum ⟨hmaximumInterior, hphysicalInterior⟩
  let base := chart.metricInCoordinates data
  let tensor := chart.tensorInCoordinates data
  let firstScalar := first ∘ chart.chart.symm
  let secondScalar := second ∘ chart.chart.symm
  let targetScalar := prescribed ∘ chart.chart.symm
  let firstHeight := fun other => profileHeight scale hscale
    (targetScalar other, positiveMatrixFrame ((base other)⁻¹) (gradient firstScalar other))
  let secondHeight := fun other => profileHeight scale hscale
    (targetScalar other, positiveMatrixFrame ((base other)⁻¹) (gradient secondScalar other))
  have hfirstCoordinate : ContDiffAt ℝ 2 firstScalar coordinate :=
    chart.scalar_contDiffAt_of_contMDiffAt_two first htarget (by simpa only [hleft] using hfirstAt)
  have hsecondCoordinate : ContDiffAt ℝ 2 secondScalar coordinate :=
    chart.scalar_contDiffAt_of_contMDiffAt_two second htarget (by simpa only [hleft] using hsecondAt)
  have hfirstHeight : heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing base firstScalar firstScalar coordinate) (firstHeight coordinate) =
        targetScalar coordinate := by
    have h := profileHeight_equation scale hscale
      (targetScalar coordinate, positiveMatrixFrame ((base coordinate)⁻¹) (gradient firstScalar coordinate))
    rwa [frame_coordinate_norm_sq base firstScalar (chart.metricInCoordinates_posDef data htarget)] at h
  have hsecondHeight : heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing base secondScalar secondScalar coordinate) (secondHeight coordinate) =
        targetScalar coordinate := by
    have h := profileHeight_equation scale hscale
      (targetScalar coordinate, positiveMatrixFrame ((base coordinate)⁻¹) (gradient secondScalar coordinate))
    rwa [frame_coordinate_norm_sq base secondScalar (chart.metricInCoordinates_posDef data htarget)] at h
  have hlaplacian (function : M → ℝ) (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function maximum) :
      data.laplacian function maximum = ∑ row, ∑ column, (base coordinate)⁻¹ row column *
        coordinateHessian base (function ∘ chart.chart.symm) coordinate row column := by
    simpa only [hleft, coordinateLaplacian, tensorTrace, base] using
      chart.laplacian_eq_coordinates_of_contMDiffAt_two data function htarget
        (by simpa only [hleft] using hfunction)
  have hfirstTrace := chart.capillary_trace_eq_chart data prescribed first scale hscale htarget
    (by simpa only [hleft] using hfirstAt)
  have hsecondTrace := chart.capillary_trace_eq_chart data prescribed second scale hscale htarget
    (by simpa only [hleft] using hsecondAt)
  rw [hleft] at hfirstTrace hsecondTrace
  have hfirstPDE := hfirstEquation maximum ⟨hmaximumInterior, hphysicalInterior⟩
  have hsecondPDE := hsecondEquation maximum ⟨hmaximumInterior, hphysicalInterior⟩
  rw [hfirstTrace, hlaplacian first hfirstAt] at hfirstPDE
  rw [hsecondTrace, hlaplacian second hsecondAt] at hsecondPDE
  have hcoordinateMaximum : IsLocalMax (fun other => firstScalar other - secondScalar other) coordinate := by
    have hinverse := chart.inverse_smooth.contMDiffAt (chart.chart.open_target.mem_nhds htarget)
    have hmax : IsLocalMax difference (chart.chart.symm coordinate) := by
      simpa only [hleft] using hlocal
    exact hmax.comp_continuous hinverse.continuousAt
  have hcomparison := profile_residual_at_local_maximum base tensor targetScalar firstScalar secondScalar
    firstHeight secondHeight coordinate hfirstCoordinate hsecondCoordinate
    (chart.metricInCoordinates_posDef data htarget) scale hscale viscosity capillarity hviscosity (capillarity * bound)
    hfirstHeight hsecondHeight
    (by simpa only [firstHeight, firstScalar, targetScalar, base, tensor, Function.comp_apply, hleft] using hfirstPDE)
    (by simpa only [secondHeight, secondScalar, targetScalar, base, tensor, Function.comp_apply, hleft] using hsecondPDE) hcoordinateMaximum
  have hmaximumLe : difference maximum ≤ bound := by
    have hscaled : capillarity * difference maximum ≤ capillarity * bound := by
      simpa only [difference, firstScalar, secondScalar, Function.comp_apply, hleft] using hcomparison
    exact (mul_le_mul_iff_right₀ hcapillarity).mp (by simpa only [mul_comm] using hscaled)
  exact (not_le_of_gt hexcess) hmaximumLe

theorem profile_subsolution_le_supersolution_on_compact_domain
    (data : SmoothInitialData M) (region : Set M) (hcompact : IsCompact region)
    (first second prescribed : M → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (viscosity capillarity : ℝ) (hviscosity : 0 ≤ viscosity) (hcapillarity : 0 < capillarity)
    (hfirst : ContinuousOn first region) (hsecond : ContinuousOn second region)
    (hfirstC2 : ∀ point ∈ interior region ∩ (𝓡∂ 3).interior M,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 first point)
    (hsecondC2 : ∀ point ∈ interior region ∩ (𝓡∂ 3).interior M,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 second point)
    (hboundary : ∀ point ∈ region,
      (point ∉ interior region ∨ (𝓡∂ 3).IsBoundaryPoint point) → first point ≤ second point)
    (hfirstEquation : ∀ point ∈ interior region ∩ (𝓡∂ 3).interior M,
      capillarity * first point ≤
        traceValue data prescribed first scale hscale point + viscosity * data.laplacian first point)
    (hsecondEquation : ∀ point ∈ interior region ∩ (𝓡∂ 3).interior M,
      traceValue data prescribed second scale hscale point + viscosity * data.laplacian second point ≤
        capillarity * second point) :
    ∀ point ∈ region, first point ≤ second point := by
  have hbound := profile_residual_comparison_on_compact_domain data region hcompact
    first second prescribed scale hscale viscosity capillarity hviscosity hcapillarity 0
    hfirst hsecond hfirstC2 hsecondC2
    (fun point hp hside => sub_nonpos.mpr (hboundary point hp hside))
    (fun point hp => by simpa only [mul_zero, sub_zero] using hfirstEquation point hp)
    hsecondEquation
  exact fun point hp => sub_nonpos.mp (hbound point hp)

end

end JSPPenrose.CapillaryTrace
