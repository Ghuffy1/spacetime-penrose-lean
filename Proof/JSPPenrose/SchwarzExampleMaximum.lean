import JSPPenrose.SchwarzExampleBase
import JSPPenrose.SurfaceScalarCalculus
import JSPPenrose.MinimumHessian

/-! The Hessian of a function at its maximum on a smooth two-manifold is negative semidefinite. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)

variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
open FiberBundle
variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
local notation "D₂" => mvfderiv (I := 𝓡 2)
theorem surface_curve_deriv {function : S → ℝ} {curve : ℝ → S} {time : ℝ}
    {vector : SurfaceTangent (curve time)}
    (hfunction : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) function (curve time))
    (hcurve : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) curve time ((1 : ℝ →L[ℝ] ℝ).smulRight vector)) :
    HasDerivAt (function ∘ curve) (mvfderiv (I := 𝓡 2) function (curve time) vector) time := by
  have hcomposition := hfunction.comp time hcurve.mdifferentiableAt
  have hchain := mvfderiv_comp time hfunction hcurve.mdifferentiableAt
  rw [mvfderiv_eq_fderiv] at hchain
  have hvalue := congrArg (fun derivative : ℝ →L[ℝ] ℝ => derivative 1) hchain
  change fderiv ℝ (function ∘ curve) time 1 =
    mvfderiv (I := 𝓡 2) function (curve time)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) curve time 1) at hvalue
  have h := (mdifferentiableAt_iff_differentiableAt.mp hcomposition).hasFDerivAt.hasDerivAt
  rw [hvalue, hcurve.mfderiv] at h
  change HasDerivAt (function ∘ curve)
    (mvfderiv (I := 𝓡 2) function (curve time) ((1 : ℝ) • vector)) time at h
  simpa only [one_smul] using h

theorem derivative_nonpos {f : ℝ → ℝ} (hm : IsLocalMax f 0) (hc : ContinuousAt f 0) :
    deriv (deriv f) 0 ≤ 0 := by
  by_contra! h
  have hn := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [hm,hn] with t ht hu
    exact le_antisymm ht hu
  have hz : deriv (deriv f) 0 = 0 := by
    simpa only [deriv_const',deriv_const] using he.deriv.deriv_eq
  exact h.ne' hz
theorem maxJet {g : S → ℝ} {p : S}
    (hs : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ g) (hm : IsLocalMax g p)
    (v : SurfaceTangent p) :
    D₂ g p v = 0 ∧
    D₂ (fun z => D₂ g z (extend SurfacePoint v z)) p v ≤ 0 := by
  let Y := extend SurfacePoint v
  let a := fun z => D₂ g z (Y z)
  have hy : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun t => TotalSpace.mk' SurfacePoint t (Y t)) p :=
    contMDiffAt_extend (𝓡 2) SurfacePoint v
  have hi : (𝓡 2).IsInteriorPoint p := BoundarylessManifold.isInteriorPoint
  obtain ⟨γ,hγ,hv⟩ := exists_isMIntegralCurveAt_of_contMDiffAt
    (I:=𝓡 2) (v:=Y) (0:ℝ) (hy.of_le (by simp)) hi
  have h₁ : deriv (g ∘ γ) =ᶠ[𝓝 (0:ℝ)] a ∘ γ := by
    filter_upwards [hv] with s ht
    exact (surface_curve_deriv (hs.mdifferentiableAt (by simp)) ht).deriv
  have ha : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ a p := hs.contMDiffAt.mvfderiv hy (by simp)
  have h₂ := surface_curve_deriv
    (show MDifferentiableAt (𝓡 2) 𝓘(ℝ,ℝ) a (γ 0) by
      rw [hγ]
      exact ha.mdifferentiableAt (by simp)) hv.hasMFDerivAt
  have hl : IsLocalMax (g ∘ γ) 0 := by
    rw [← hγ] at hm
    exact hm.comp_continuous hv.continuousAt
  constructor
  · have eq := h₁.self_of_nhds.symm.trans hl.deriv_eq_zero
    change a (γ 0) = 0 at eq
    rw [hγ] at eq
    simpa only [a,Y,extend_apply_self] using eq
  have hi' := derivative_nonpos hl (hs.continuous.continuousAt.comp hv.continuousAt)
  rw [h₁.deriv_eq,h₂.deriv,hγ] at hi'
  simpa only [Y,a,extend_apply_self] using hi'
theorem surfaceMaximum (Y : EmbeddedSurface X S) (d : SmoothInitialData X) {g : S → ℝ} {p : S}
    (hs : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ g) (hm : IsLocalMax g p)
    (v : SurfaceTangent p) : Y.surfaceHessian d g p v v ≤ 0 := by
  have h := Y.surfaceHessian_apply_of_field d (hs p)
    (mdifferentiableAt_extend (𝓡 2) SurfacePoint v) v
  rw [extend_apply_self,(maxJet hs hm _).1,sub_zero] at h
  rw [h]
  exact (maxJet hs hm v).2

end SchwarzExample

end JSPPenrose.FixedProfileJet.ExhaustionData
