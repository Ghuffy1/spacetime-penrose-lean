module

public import JSPPenrose.GlobalGradientBound
public import JSPPenrose.SmoothEnclosingSurface
public import JSPPenrose.BoundaryNormal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
The normal derivative of a scalar is bounded by its metric gradient norm.
On any smooth compact surface this gives an intrinsic Hausdorff-area bound
for its flux. The prescribed inward derivative minus one gives outward
flux equal to the original boundary area. A separate geometric divergence
identity is still needed to compare these two fluxes for every enclosure.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem norm_derivative_le_gradientNorm_mul (data : SmoothInitialData M)
    (function : M → ℝ) (point : M) (vector : SpatialTangent point) :
    ‖mvfderiv (I := 𝓡∂ 3) function point vector‖ ≤
      data.tangentNorm point (data.gradient function point) * data.tangentNorm point vector := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  have hinner : ‖data.metric.inner point (data.gradient function point) vector‖ ≤
      data.tangentNorm point (data.gradient function point) *
        data.tangentNorm point vector := by
    rw [data.tangentNorm_eq_bundle_norm, data.tangentNorm_eq_bundle_norm]
    change ‖inner ℝ (data.gradient function point) vector‖ ≤ _
    exact norm_inner_le_norm (𝕜 := ℝ) (data.gradient function point) vector
  simpa only [data.gradient_pairing] using hinner

theorem norm_derivative_le_gradientNorm (data : SmoothInitialData M)
    (function : M → ℝ) (point : M) (vector : SpatialTangent point)
    (hunit : data.tangentNorm point vector ≤ 1) :
    ‖mvfderiv (I := 𝓡∂ 3) function point vector‖ ≤
      data.tangentNorm point (data.gradient function point) := by
  calc
    _ ≤ data.tangentNorm point (data.gradient function point) * data.tangentNorm point vector :=
      data.norm_derivative_le_gradientNorm_mul function point vector
    _ ≤ data.tangentNorm point (data.gradient function point) * 1 :=
      mul_le_mul_of_nonneg_left hunit (data.tangentNorm_nonneg _ _)
    _ = _ := mul_one _

variable [T2Space M]

local instance scalarSurfaceFluxBoundMeasurableSpace : MeasurableSpace M := borel M
local instance scalarSurfaceFluxBoundBorelSpace : BorelSpace M := ⟨rfl⟩

theorem norm_integral_surface_normalDerivative_le (data : SmoothInitialData M)
    (surface : SmoothClosedSurface M) (function : M → ℝ)
    (normal : SpatialVectorField M)
    (hunit : ∀ point ∈ surface.carrier, data.tangentNorm point (normal point) ≤ 1)
    (bound : ℝ)
    (hbound : ∀ point ∈ surface.carrier,
      data.tangentNorm point (data.gradient function point) ≤ bound) :
    ‖∫ point in surface.carrier,
      mvfderiv (I := 𝓡∂ 3) function point (normal point) ∂data.surfaceAreaMeasure‖ ≤
      bound * surface.realArea data := by
  letI : IsFiniteMeasure (data.surfaceAreaMeasure.restrict surface.carrier) :=
    isFiniteMeasure_restrict.mpr (surface.area_lt_top data).ne
  have hnorm : ∀ᵐ point ∂data.surfaceAreaMeasure.restrict surface.carrier,
      ‖mvfderiv (I := 𝓡∂ 3) function point (normal point)‖ ≤ bound := by
    filter_upwards [ae_restrict_mem surface.isClosed.measurableSet] with point hpoint
    exact (data.norm_derivative_le_gradientNorm function point (normal point)
      (hunit point hpoint)).trans (hbound point hpoint)
  have hintegral := norm_integral_le_of_norm_le_const hnorm
  simpa only [Measure.real, Measure.restrict_apply_univ, SmoothClosedSurface.realArea,
    SmoothClosedSurface.area] using hintegral

def surfaceNormalExtension (data : SmoothInitialData M) (surface : ClosedSurface M)
    (normal : surface.embedded.UnitNormalField data) : SpatialVectorField M := by
  classical
  exact fun point => if hpoint : point ∈ surface.carrier then normal.value ⟨point, hpoint⟩ else 0

theorem tangentNorm_surfaceNormalExtension_of_mem (data : SmoothInitialData M)
    (surface : ClosedSurface M) (normal : surface.embedded.UnitNormalField data)
    {point : M} (hpoint : point ∈ surface.carrier) :
    data.tangentNorm point (data.surfaceNormalExtension surface normal point) = 1 := by
  rw [surfaceNormalExtension, dif_pos hpoint]
  have hsquare : data.tangentNorm point (normal.value ⟨point, hpoint⟩) ^ 2 = 1 := by
    rw [data.tangentNorm_sq]
    exact (normal.isUnitNormal ⟨point, hpoint⟩).1
  nlinarith [data.tangentNorm_nonneg point (normal.value ⟨point, hpoint⟩)]

theorem closedSurface_normalDerivative_continuous (data : SmoothInitialData M)
    (surface : ClosedSurface M) (normal : surface.embedded.UnitNormalField data)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) :
    Continuous (fun point : surface.carrier =>
      mvfderiv (I := 𝓡∂ 3) function point.val (normal.value point)) := by
  rw [continuous_iff_continuousAt]
  intro point
  have hlocal : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun actual => mvfderiv (I := 𝓡∂ 3) function actual
        (normal.extension point actual)) point.val :=
    (hsmooth.contMDiffAt (x := point.val)).mvfderiv (normal.extension_smooth point) (by simp)
  apply (hlocal.continuousAt.comp continuous_subtype_val.continuousAt).congr
  filter_upwards [normal.extension_agrees point] with other hother
  exact congrArg (fun vector => mvfderiv (I := 𝓡∂ 3) function other.val vector) hother

theorem closedSurface_normalDerivative_integrable (data : SmoothInitialData M)
    (surface : ClosedSurface M) (normal : surface.embedded.UnitNormalField data)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) :
    IntegrableOn (fun point => mvfderiv (I := 𝓡∂ 3) function point
      (data.surfaceNormalExtension surface normal point)) surface.carrier data.surfaceAreaMeasure := by
  have hcontinuous : ContinuousOn (fun point => mvfderiv (I := 𝓡∂ 3) function point
      (data.surfaceNormalExtension surface normal point)) surface.carrier := by
    rw [continuousOn_iff_continuous_restrict]
    convert data.closedSurface_normalDerivative_continuous surface normal function hsmooth using 1
    ext point
    change mvfderiv (I := 𝓡∂ 3) function point.val
      (data.surfaceNormalExtension surface normal point.val) = _
    rw [surfaceNormalExtension, dif_pos point.property]
  have hfinite : data.surfaceAreaMeasure surface.carrier < ⊤ := by
    simpa only [surface.area_eq] using surface.area_lt_top data
  exact hcontinuous.integrableOn_of_subset_isCompact surface.isCompact
    surface.isClosed.measurableSet Subset.rfl hfinite.ne

theorem norm_integral_closedSurface_normalDerivative_le (data : SmoothInitialData M)
    (surface : ClosedSurface M) (normal : surface.embedded.UnitNormalField data)
    (function : M → ℝ) (bound : ℝ)
    (hbound : ∀ point ∈ surface.carrier,
      data.tangentNorm point (data.gradient function point) ≤ bound) :
    ‖∫ point in surface.carrier,
      mvfderiv (I := 𝓡∂ 3) function point
        (data.surfaceNormalExtension surface normal point) ∂data.surfaceAreaMeasure‖ ≤
      bound * surface.realArea data := by
  have hestimate := data.norm_integral_surface_normalDerivative_le
    surface.toSmoothClosedSurface function (data.surfaceNormalExtension surface normal)
    (fun point hpoint => (data.tangentNorm_surfaceNormalExtension_of_mem
      surface normal hpoint).le) bound hbound
  simpa only [ClosedSurface.toSmoothClosedSurface_carrier,
    ClosedSurface.toSmoothClosedSurface_realArea] using hestimate

def originalBoundaryOutwardFluxDensity (data : SmoothInitialData M)
    (function : M → ℝ) (point : M) : ℝ := by
  classical
  exact if hpoint : point ∈ (𝓡∂ 3).boundary M then
    -mvfderiv (I := 𝓡∂ 3) function point
      (data.boundaryUnitNormal.value ⟨point, hpoint⟩)
  else 0

theorem integral_originalBoundaryOutwardFluxDensity (data : SmoothInitialData M)
    (function : M → ℝ)
    (hneumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = -1) :
    (∫ point in (𝓡∂ 3).boundary M,
      data.originalBoundaryOutwardFluxDensity function point ∂data.surfaceAreaMeasure) =
      data.boundarySurface.realArea data := by
  have hconstant : (data.originalBoundaryOutwardFluxDensity function) =ᵐ[
      data.surfaceAreaMeasure.restrict ((𝓡∂ 3).boundary M)] (fun _ => (1 : ℝ)) := by
    filter_upwards [ae_restrict_mem data.compact_boundary.isClosed.measurableSet]
      with point hpoint
    simp only [originalBoundaryOutwardFluxDensity, dif_pos hpoint, hneumann ⟨point, hpoint⟩,
      neg_neg]
  rw [integral_congr_ae hconstant, integral_const, smul_eq_mul, mul_one]
  simp only [Measure.real, Measure.restrict_apply_univ]
  change (data.surfaceAreaMeasure ((𝓡∂ 3).boundary M)).toReal = _
  change (data.surfaceAreaMeasure data.boundarySurface.carrier).toReal = _
  rw [← data.boundarySurface.area_eq]
  rfl

theorem boundaryArea_le_surfaceArea_mul_of_flux_identity (data : SmoothInitialData M)
    (surface : SmoothClosedSurface M) (region : Set M) (function : M → ℝ)
    (normal : SpatialVectorField M)
    (hunit : ∀ point ∈ surface.carrier, data.tangentNorm point (normal point) ≤ 1)
    (bound : ℝ)
    (hbound : ∀ point ∈ surface.carrier,
      data.tangentNorm point (data.gradient function point) ≤ bound)
    (hneumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = -1)
    (hlaplacian : ∀ point ∈ region, data.laplacian function point ≤ 0)
    (hregion : MeasurableSet region)
    (hflux :
      (∫ point in surface.carrier,
        mvfderiv (I := 𝓡∂ 3) function point (normal point) ∂data.surfaceAreaMeasure) +
        (∫ point in (𝓡∂ 3).boundary M,
          data.originalBoundaryOutwardFluxDensity function point ∂data.surfaceAreaMeasure) =
        ∫ point in region, data.laplacian function point ∂data.volume) :
    data.boundarySurface.realArea data ≤ bound * surface.realArea data := by
  have hnonpositive : (∫ point in region, data.laplacian function point ∂data.volume) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    exact hlaplacian point hpoint
  rw [data.integral_originalBoundaryOutwardFluxDensity function hneumann] at hflux
  have hnormalBound := data.norm_integral_surface_normalDerivative_le
    surface function normal hunit bound hbound
  have habsolute := neg_le_abs
    (∫ point in surface.carrier,
      mvfderiv (I := 𝓡∂ 3) function point (normal point) ∂data.surfaceAreaMeasure)
  rw [Real.norm_eq_abs] at hnormalBound
  linarith

end

end JSPPenrose.SmoothInitialData
