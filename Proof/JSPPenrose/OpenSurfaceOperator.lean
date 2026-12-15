import JSPPenrose.OpenSurfaceGauss
import JSPPenrose.OpenSurfaceConnection

/-! The logarithmic interpolation inequality can be checked on individual open components. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {S : Type*} [TopologicalSpace S]
    {c : OpenPartialHomeomorph (ℝ × S) M} {r t : ℝ}
    {σ : HorizonSign} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {A H : Set M} {μ : ℝ}

variable [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {Y : EmbeddedSurface M S} {N : Y.UnitNormalField (data.traceShift σ k)}

open TopologicalSpace EmbeddedSurface
variable {X : Y.UnitNormalField data} {U : Opens S} {z : U}
set_option maxHeartbeats 400000

theorem open_surface_operator (X : Y.UnitNormalField data) (σ : HorizonSign) (U : Opens S)
    (f : S → ℝ) (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (t : ℝ) (z : U) (hz : (𝓡∂ 3).IsInteriorPoint (Y.map z.val)) :
    (Y.openRestriction U).surfaceDriftOperator data ((Y.openRestriction U).gaussCurvature data)
      (t • (X.openRestriction U).signedStabilityDrift σ) (fun y => f y.val) z =
    Y.surfaceDriftOperator data (Y.gaussCurvature data) (t • X.signedStabilityDrift σ) f z.val := by
  have h' : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y : U => f y.val) := hf.comp (contMDiff_subtype_val)
  have hg (y : U) := Y.openRestriction_surfaceGradient data U f y
    (hf.mdifferentiableAt (by simp))
  have hl := open_surface_divergence Y data U (Y.surfaceGradient data f)
    ((Y.openRestriction U).surfaceGradient data (fun y => f y.val)) z hz
    (Y.surfaceGradient_smoothAt data hf.contMDiffAt)
    ((Y.openRestriction U).surfaceGradient_smoothAt data h'.contMDiffAt) hg
  have hv (y : U) :
      (t • (X.openRestriction U).signedStabilityDrift σ) y =
        (t • X.signedStabilityDrift σ) y.val := by
    change t • (X.openRestriction U).signedStabilityDrift σ y = _
    rw [open_surface_drift]
    rfl
  have hV := open_surface_divergence Y data U (t • X.signedStabilityDrift σ)
    (t • (X.openRestriction U).signedStabilityDrift σ) z hz
    ((show ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun _ : S => t) z.val from
      contMDiffAt_const).smul_section ((X.signedStabilityDrift_smooth σ).contMDiffAt))
    ((show ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun _ : U => t) z from
      contMDiffAt_const).smul_section (((X.openRestriction U).signedStabilityDrift_smooth σ).contMDiffAt))
    hv
  unfold surfaceDriftOperator surfaceLaplacian
  rw [hl,hV,hv,hg,open_surface_gauss X U z hz,Y.openRestriction_inducedMetric]
  rfl

end JSPPenrose.FixedProfileJet.ExhaustionData
