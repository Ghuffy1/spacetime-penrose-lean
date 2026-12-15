module

public import JSPPenrose.EnclosureGreenFormula
public import JSPPenrose.BoundaryAreaPositive
public import JSPPenrose.ScalarSurfaceFluxBound
public import JSPPenrose.InteriorSurfaceCorrespondence
public import JSPPenrose.ActualScalarSecondDerivativeDecay

/-!
A positive lower bound for the actual minimum smooth enclosing area.
The scalar's prescribed physical normal derivative, its nonpositive
Laplacian and its bounded metric gradient control every end enclosure.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

namespace EndEnclosure

theorem boundary_area_le_gradient_bound_mul_area
    {surface : ClosedSurface M} {endChart : AsymptoticEnd M}
    (enclosure : EndEnclosure surface ((𝓡∂ 3).boundary M) endChart)
    (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hneumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = -1)
    (hlaplacian : ∀ point, data.laplacian function point ≤ 0)
    (bound : ℝ)
    (hbound : ∀ point, data.tangentNorm point (data.gradient function point) ≤ bound) :
    data.boundarySurface.realArea data ≤ bound * surface.realArea data := by
  let normal := data.surfaceNormalExtension surface (enclosure.outwardNormal data)
  have hunit : ∀ point ∈ surface.toSmoothClosedSurface.carrier,
      data.tangentNorm point (normal point) ≤ 1 := by
    intro point hpoint
    exact (data.tangentNorm_surfaceNormalExtension_of_mem
      surface (enclosure.outwardNormal data) hpoint).le
  have hflux := (enclosure.integral_laplacian_eq_boundaryFlux data function hfunction).symm
  have harea := data.boundaryArea_le_surfaceArea_mul_of_flux_identity
    surface.toSmoothClosedSurface enclosure.region function normal hunit bound
    (fun point _ => hbound point) hneumann (fun point _ => hlaplacian point)
    enclosure.isClosed.measurableSet hflux
  simpa only [ClosedSurface.toSmoothClosedSurface_realArea] using harea

end EndEnclosure

namespace SmoothInitialData

theorem minimumSmoothEnclosingArea_lower_bound
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hneumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = -1)
    (hlaplacian : ∀ point, data.laplacian function point ≤ 0)
    (bound : ℝ) (hboundPositive : 0 < bound)
    (hbound : ∀ point, data.tangentNorm point (data.gradient function point) ≤ bound) :
    data.boundarySurface.realArea data / bound ≤ data.minimumSmoothEnclosingArea := by
  have hinteriorNonempty : data.interiorEnclosingSurfaces.Nonempty := by
    obtain ⟨surface, hsurface⟩ := data.interiorSmoothEnclosingSurfaces_nonempty
    exact ⟨surface.toClosedSurface hsurface.2,
      surface.toClosedSurface_encloses hsurface.2 hsurface.1, hsurface.2⟩
  have hendNonempty : (data.endEnclosingSurfaces endChart).Nonempty :=
    (data.endEnclosingSurfaces_nonempty_iff endChart hdecay hcore).mpr hinteriorNonempty
  rw [← data.minimumEndEnclosingArea_eq_smooth endChart hdecay hcore]
  apply le_csInf (hendNonempty.image (fun surface => surface.realArea data))
  rintro area ⟨surface, hsurface, rfl⟩
  obtain ⟨enclosure⟩ := hsurface
  apply (div_le_iff₀ hboundPositive).mpr
  have harea := enclosure.boundary_area_le_gradient_bound_mul_area data function hfunction
    hneumann hlaplacian bound hbound
  simpa only [mul_comm bound] using harea

theorem minimumSmoothEnclosingArea_pos_of_scalar
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (hdecay : endChart.HasRequiredDecay data)
    (hboundary : ((𝓡∂ 3).boundary M).Nonempty)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hfirst : DerivativeDecay 1 1 (function ∘ endChart.chart.symm))
    (hneumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = -1)
    (hlaplacian : ∀ point, data.laplacian function point ≤ 0) :
    0 < data.minimumSmoothEnclosingArea := by
  have hcore := hboundary.mono endChart.boundary_subset
  obtain ⟨bound, hboundPositive, hbound⟩ :=
    endChart.exists_global_gradientNorm_bound data hdecay hcore function hfunction hfirst
  exact (div_pos (data.boundary_realArea_pos hboundary) hboundPositive).trans_le
    (data.minimumSmoothEnclosingArea_lower_bound endChart hdecay hcore function hfunction
      hneumann hlaplacian bound hboundPositive hbound)

theorem minimumSmoothEnclosingArea_pos
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (hdecay : endChart.HasRequiredDecay data)
    (hboundary : ((𝓡∂ 3).boundary M).Nonempty) :
    0 < data.minimumSmoothEnclosingArea := by
  have hcore := hboundary.mono endChart.boundary_subset
  obtain ⟨coefficients, function, hsmooth, _hpositive, hneumann, _hlimit,
    _hweak, hequation, hsecond⟩ :=
    endChart.exists_positive_smooth_scalar_with_second_derivative_decay data hdecay hcore
  have hlaplacian (point : M) : data.laplacian function point ≤ 0 := by
    have hdrift : 0 ≤ coefficients.drift point :=
      (Real.sqrt_nonneg _).trans (coefficients.drift_dominates point)
    have hsource : 0 ≤ data.regularizedLaplacianSource function coefficients.drift
        coefficients.regularizer coefficients.forcing point := by
      exact add_nonneg (mul_nonneg hdrift (Real.sqrt_nonneg _))
        (coefficients.forcing_pos point).le
    linarith [hequation point]
  exact data.minimumSmoothEnclosingArea_pos_of_scalar endChart hdecay hboundary
    function hsmooth (hsecond.mono_order (by norm_num)) hneumann hlaplacian

end SmoothInitialData

end

end JSPPenrose
