module
public import ProfileEstimates.GradientPhase
import all ProfileEstimates.GradientDrop
public import PoissonPorts.GradientRescaling
public import JSPPenrose.WeakGradientDilation

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.ScaledSlope
open MeasureTheory Filter Set Metric NormedSpace Manifold SmoothCoordinateChart FixedProfileJet
open GradientDrop GradientPhase CompactFlatHessian
open EllipticPdes.Embedding
open scoped Manifold Topology ContDiff ENNReal

theorem fderiv_zoom (φ : SpatialPoint → ℝ) (center : SpatialPoint) {r : ℝ} (hr : 0<r) (x : SpatialPoint) :
    fderiv ℝ (φ ∘ positiveAffineEquiv center hr) x = r • fderiv ℝ φ (positiveAffineEquiv center hr x) := by
  apply ContinuousLinearMap.ext
  intro d
  have h := congrArg (fun deriv => deriv (fun _ : Fin 1 => d))
    (iteratedFDeriv_affine_rescale φ center r hr 1 x)
  simpa only [iteratedFDeriv_one_apply,ContinuousMultilinearMap.smul_apply,pow_one,
    ContinuousLinearMap.smul_apply,positiveAffineEquiv_apply,Function.comp_def] using h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The whole Bochner test identity in normalized coordinates, at arbitrary positive
spatial and slope scales. The volume-density Jacobian is accounted for on both sides. -/
theorem scaled_bochner_weak [T2Space M] (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hint : ∀ x∈c.chart.source, (𝓡∂ 3).IsInteriorPoint x) {U : Set SpatialPoint}
    (hU : IsOpen U) (hu : U ⊆ c.chart.target) (f : SpatialPoint → ℝ) (hf : ContDiffOn ℝ 2 f U)
    (center : SpatialPoint) {r m : ℝ} (hr : 0<r) (hm : 0<m) {J : Set SpatialPoint}
    (hJ : IsCompact J) (hJU : positiveAffineEquiv center hr '' J ⊆ U) :
    let T := positiveAffineEquiv center hr
    ∀ φ : SpatialPoint → ℝ, ContDiffOn ℝ 1 φ (T ⁻¹' U) → HasCompactSupport φ → tsupport φ ⊆ interior J →
      (∫ x in J, (r^2 / m^2 * c.bochnerDivergenceDensity data f (T x)) * φ x) =
        ∫ x in J, fderiv ℝ φ x ((r / m^2) • deficitFlux c data f (T x)) := by
  intro T φ hφ hc hs
  let homeo := (Homeomorph.smul (Units.mk0 r hr.ne')).trans (Homeomorph.addLeft center)
  let ψ := φ ∘ T.symm
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph homeo.symm
  have hψs : tsupport ψ ⊆ interior (T '' J) := by
    change tsupport (φ ∘ homeo.symm) ⊆ interior (homeo '' J)
    rw [tsupport_comp_homeomorph,← homeo.image_interior]
    intro x hx
    exact ⟨homeo.symm x,hs hx,homeo.apply_symm_apply _⟩
  have hψ : ContDiffOn ℝ 1 ψ U := hφ.comp
    ((contDiff_positiveAffineEquiv_inverse center hr).of_le (by simp)).contDiffOn
    (fun x hx => by change T (T.symm x) ∈ U; simpa)
  have he := bochner_deficit_weak_on_compact c data hint hU hJU
    (hJ.image homeo.continuous) hu hf hψ hψc hψs
  have hd (x : SpatialPoint) : fderiv ℝ φ x = r • fderiv ℝ ψ (T x) := by
    have h := fderiv_zoom ψ center hr x
    simpa only [ψ,Function.comp_assoc,MeasurableEquiv.symm_comp_self,Function.comp_id,T] using h
  have hleft : (fun x => (r^2/m^2*c.bochnerDivergenceDensity data f (T x))*φ x) =
      (fun y => (r^2/m^2)*(c.bochnerDivergenceDensity data f y * ψ y)) ∘ T := by
    funext x; simp [ψ,mul_assoc]
  have hright : (fun x => fderiv ℝ φ x ((r/m^2) • deficitFlux c data f (T x))) =
      (fun y => (r^2/m^2)*fderiv ℝ ψ y (deficitFlux c data f y)) ∘ T := by
    funext x
    rw [hd,ContinuousLinearMap.smul_apply,map_smul]
    simp only [Function.comp_apply,smul_eq_mul]; ring
  rw [hleft,hright]
  let a : SpatialPoint → ℝ := fun y => (r^2/m^2)*(c.bochnerDivergenceDensity data f y * ψ y)
  let b : SpatialPoint → ℝ := fun y => (r^2/m^2)*fderiv ℝ ψ y (deficitFlux c data f y)
  change (∫ x in J, a (positiveAffineEquiv center hr x)) = ∫ x in J, b (positiveAffineEquiv center hr x)
  rw [setIntegral_comp_positiveAffineEquiv center hr J a,setIntegral_comp_positiveAffineEquiv center hr J b]
  simp only [a,b,integral_const_mul,he]

/-- The same principal matrix, a drift scaled by r/m², and the gradient
of the true normalized physical slope deficit enter the translated equation. -/
theorem scaled_deficit_constitutive (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale τ a : ℝ) (hscale : 0<scale) {U : Set SpatialPoint} (hU : IsOpen U)
    (hu : U ⊆ c.chart.target) (f Z : SpatialPoint → ℝ) (K : TensorField) (hf : ContDiffOn ℝ 2 f U)
    (center : SpatialPoint) {r m : ℝ} (hr : 0<r) (hm : 0<m) (x : SpatialPoint)
    (hx : positiveAffineEquiv center hr x ∈ U)
    (heq : ChartTraceEquation c data scale τ a hscale Z f K (positiveAffineEquiv center hr x)) :
    let T := positiveAffineEquiv center hr
    let s := fun y => m^2 - c.profileSlopeSquareInChart data f y
    let normalized := fun y => (m^2)⁻¹ * s (T y)
    (r/m^2) • deficitFlux c data f (T x) =
      chartDeficitPrincipal c data scale hscale f Z (T x) (gradient normalized x) +
      (r/m^2) • chartDeficitDrift c data scale τ a hscale f Z K (T x) := by
  intro T s normalized
  have hd : gradient normalized x = (r/m^2) • gradient s (T x) := by
    change (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ ((m^2)⁻¹ • (s ∘ T)) x) = _
    rw [fderiv_const_smul_field,Pi.smul_apply, fderiv_zoom,smul_smul,LinearIsometryEquiv.map_smul]
    congr 1
    ring
  rw [chart_deficit_constitutive_law c data scale τ a (m^2) hscale hU hu f Z K hf hx heq,
    smul_add,hd,map_smul]

end JSPPenrose.ScaledSlope
#print axioms JSPPenrose.ScaledSlope.scaled_bochner_weak
#print axioms JSPPenrose.ScaledSlope.scaled_deficit_constitutive
