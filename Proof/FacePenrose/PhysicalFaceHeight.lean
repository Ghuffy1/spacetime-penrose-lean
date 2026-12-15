module

public import FacePenrose.ContinuousBoundaryFlux
public import FacePenrose.ProductFaceDerivatives
public import WeakPenrose.BoundaryCriticalHeight

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.ClosedFloorEstimates

open Filter Matrix MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise
open CoupledWarp NeumannReflection HalfSpaceClassicalWeakForm

theorem faceSlopeSquare_nonneg (normal : SpatialIndex) (metric : TensorField)
    (function : SpatialPoint → ℝ) (point : SpatialPoint)
    (hpositive : (metric point).PosDef) :
    0 ≤ faceSlopeSquare normal metric function point := by
  let covector : CartesianPoint := fun index => withinPartial normal index function point
  rw [faceSlopeSquare_eq_dotProduct]
  simpa only [star_trivial] using hpositive.inv.posSemidef.dotProduct_mulVec_nonneg covector

theorem normal_prescribed_derivative_eq_zero_of_physical_weak_flux
    (normal : SpatialIndex) {region : Set SpatialPoint} (hregion : IsOpen region)
    (prescribed : SpatialPoint → ℝ)
    (flux : SpatialPoint → CartesianPoint) (source : SpatialPoint → ℝ)
    (hflux : ContinuousOn flux (region ∩ closedUpperHalfSpace normal))
    (hsource : ContinuousOn source (region ∩ closedUpperHalfSpace normal))
    (hweak : ∀ test : SpatialPoint → ℝ, IsTest region test →
      (∫ point in region ∩ {point | 0 < point normal},
        (∑ index, partialDerivative index test point * flux point index) -
          test point * source point) = 0)
    {point : SpatialPoint} (hpoint : point ∈ region) (hface : point normal = 0)
    (principal : CovariantTensor) (hprincipal : 0 < principal normal normal)
    (hmixed : ∀ index, index ≠ normal → principal normal index = 0)
    (htraceFlux : flux point normal =
      ∑ index, principal normal index * withinPartial normal index prescribed point) :
    withinPartial normal normal prescribed point = 0 := by
  have hnormal := normal_flux_eq_zero_of_continuous_local_weak_equation normal hregion
    flux source hflux hsource hweak point hpoint hface
  rw [htraceFlux, Finset.sum_eq_single normal] at hnormal
  · exact (mul_eq_zero.mp hnormal).resolve_left hprincipal.ne'
  · intro index _ hindex
    rw [hmixed index hindex, zero_mul]
  · simp

/-- Finite-regularity product-face equations make the within derivative of the implicit
height vanish at a face minimum. The two pointwise trace operators refer to the first
equation and to the normal row of the second flux with zero boundary tensor. -/
theorem height_critical_of_product_face_equations
    (normal : SpatialIndex) (metric : TensorField)
    (function prescribed height : SpatialPoint → ℝ)
    (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ time, 0 < lapse time) (hmonotone : Monotone lapse)
    (base : SpatialPoint) (radius : ℝ) {point : SpatialPoint}
    (hpoint : point ∈ ball base radius) (hface : point normal = 0)
    (hminimum : IsLocalMinOn height (closedUpperHalfSpace normal) point)
    (hfunction : ∀ other ∈ ball base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 2 function (closedUpperHalfSpace normal) other)
    (hprescribed : DifferentiableWithinAt ℝ prescribed (closedUpperHalfSpace normal) point)
    (htrace : ∀ other ∈ ball base radius, other normal = 0 → function other = 0)
    (hmetric : ∀ᶠ other in 𝓝[closedUpperHalfSpace normal] point, (metric other).PosDef)
    (hinverse : ∀ row column, DifferentiableWithinAt ℝ (fun other => (metric other)⁻¹ row column)
      (closedUpperHalfSpace normal) point)
    (hrow : ∀ index, (fun other => metric other normal index) =ᶠ[𝓝[closedUpperHalfSpace normal] point]
      (fun _ => if index = normal then 1 else 0))
    (hcolumn : ∀ index, (fun other => metric other index normal) =ᶠ[𝓝[closedUpperHalfSpace normal] point]
      (fun _ => if index = normal then 1 else 0))
    (hstationary : ∀ row column, partialDerivativeWithin (closedUpperHalfSpace normal) normal
      (fun other => metric other row column) point = 0)
    (principal : CovariantTensor) (hprincipal : 0 < principal normal normal)
    (hmixed : ∀ index, index ≠ normal →
      principal index normal = 0 ∧ principal normal index = 0)
    (hfirst : (∑ row, ∑ column, principal row column *
      faceHessian normal metric function point row column) = 0)
    (flux : SpatialPoint → CartesianPoint) (source : SpatialPoint → ℝ)
    (hflux : ContinuousOn flux (ball base radius ∩ closedUpperHalfSpace normal))
    (hsource : ContinuousOn source (ball base radius ∩ closedUpperHalfSpace normal))
    (hweak : ∀ test : SpatialPoint → ℝ, IsTest (ball base radius) test →
      (∫ point in ball base radius ∩ {point | 0 < point normal},
        (∑ index, partialDerivative index test point * flux point index) -
          test point * source point) = 0)
    (fluxPrincipal : CovariantTensor) (hfluxPrincipal : 0 < fluxPrincipal normal normal)
    (hfluxMixed : ∀ index, index ≠ normal → fluxPrincipal normal index = 0)
    (htraceFlux : flux point normal =
      ∑ index, fluxPrincipal normal index * withinPartial normal index prescribed point)
    (hheight : ∀ᶠ other in 𝓝[closedUpperHalfSpace normal] point,
      heightResidual lapse (faceSlopeSquare normal metric function other) (height other) =
        prescribed other) :
    HasFDerivWithinAt height (0 : SpatialPoint →L[ℝ] ℝ) (closedUpperHalfSpace normal) point := by
  have hhalf : point ∈ closedUpperHalfSpace normal := by
    change 0 ≤ point normal
    rw [hface]
  have hconnection := coordinateChristoffelWithin_normal_eq_zero normal metric hhalf
    (hmetric.self_of_nhdsWithin hhalf).det_pos.ne' hrow hcolumn hstationary
  have hsecond := normal_second_derivative_eq_zero_of_product_face normal metric function base radius
    hpoint hface hfunction htrace hconnection principal hprincipal hmixed hfirst
  have hfunctionAt := hfunction point ⟨hpoint, hhalf⟩
  have htangent (index : SpatialIndex) (hindex : index ≠ normal) :
      withinPartial normal index function point = 0 :=
    withinPartial_tangent_zero_of_trace normal index hindex base radius hpoint hface
      (hfunctionAt.differentiableWithinAt (by norm_num)) htrace
  have hmetricBlocks : ∀ᶠ other in 𝓝[closedUpperHalfSpace normal] point, ∀ index,
      metric other normal index = (if index = normal then 1 else 0) ∧
        metric other index normal = (if index = normal then 1 else 0) :=
    eventually_all.mpr fun index => (hrow index).and (hcolumn index)
  have hinverseBlocks : ∀ᶠ other in 𝓝[closedUpperHalfSpace normal] point, ∀ index,
      (metric other)⁻¹ normal index = (if index = normal then 1 else 0) ∧
        (metric other)⁻¹ index normal = (if index = normal then 1 else 0) := by
    filter_upwards [hmetric, hmetricBlocks] with other hdet hblocks
    exact inverseMetric_normal_row_column normal hdet.det_pos.ne'
      (fun index => (hblocks index).1) (fun index => (hblocks index).2)
  have hslope := faceSlopeSquare_normal_derivative_eq_zero normal metric function hhalf hfunctionAt
    hinverse hinverseBlocks htangent hsecond
  have hnormal := normal_prescribed_derivative_eq_zero_of_physical_weak_flux normal isOpen_ball
    prescribed flux source hflux hsource hweak hpoint hface fluxPrincipal hfluxPrincipal hfluxMixed htraceFlux
  exact implicit_height_critical_at_flat_face lapse hlapse hpositive hmonotone normal height prescribed
    (faceSlopeSquare normal metric function) hface hminimum hprescribed
    (faceSlopeSquare_differentiableWithinAt normal metric function hhalf hfunctionAt hinverse)
    (hmetric.mono fun other hpos => faceSlopeSquare_nonneg normal metric function other hpos)
    hheight hnormal hslope

end JSPPenrose.ClosedFloorEstimates
