module

public import JSPPenrose.SurfaceAffineDrift
public import JSPPenrose.SurfaceLogLapseInterpolation

/-!
The positive logarithmic lapse family for scaled drift has a uniform
operator lower bound. The two positive eigenfunction equations are
explicit inputs to this interpolation step.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem surfaceGroundStateDrift_smoothAt (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (field : SurfaceVectorField S)
    (function : S → ℝ) (point : S)
    (hfield : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (field other)) point)
    (hfunction : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ function point)
    (hnonzero : function point ≠ 0) :
    ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other
        (surface.surfaceGroundStateDrift data field function other)) point :=
  hfield.sub_section (surface.surfaceLogarithmicGradient_smoothAt data hfunction hnonzero)

theorem logLapseInterpolation_operator_lower_bound (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (potential : S → ℝ) (field : SurfaceVectorField S)
    (first second : S → ℝ) (firstEigenvalue secondEigenvalue parameter : ℝ)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hfirstPositive : ∀ point, 0 < first point)
    (hsecondPositive : ∀ point, 0 < second point)
    (hfirstEquation : ∀ point, surface.surfaceDriftOperator data potential field first point =
      firstEigenvalue * first point)
    (hsecondEquation : ∀ point, surface.surfaceDriftOperator data potential 0 second point =
      secondEigenvalue * second point)
    (hparameterNonnegative : 0 ≤ parameter) (hparameterAtMostOne : parameter ≤ 1)
    (point : S) :
    min firstEigenvalue secondEigenvalue ≤
      surface.surfaceDriftOperator data potential (parameter • field)
        (logLapseInterpolation first second parameter) point /
      logLapseInterpolation first second parameter point := by
  have hzero : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other : S => TotalSpace.mk' SurfacePoint other ((0 : SurfaceVectorField S) other)) point :=
    contMDiffAt_zeroSection ℝ (SurfaceTangent : S → Type _)
  have hfirstField := surface.surfaceGroundStateDrift_smoothAt data field first point
    hfield.contMDiffAt hfirst.contMDiffAt (hfirstPositive point).ne'
  have hsecondField := surface.surfaceGroundStateDrift_smoothAt data 0 second point
    hzero hsecond.contMDiffAt (hsecondPositive point).ne'
  have hfirstPotential := surface.surfaceGroundStateDrift_of_eigenfunction data potential field
    first firstEigenvalue point hfirst.contMDiffAt (hfirstPositive point)
    hfield.contMDiffAt (hfirstEquation point)
  have hsecondPotential := surface.surfaceGroundStateDrift_of_eigenfunction data potential 0
    second secondEigenvalue point hsecond.contMDiffAt (hsecondPositive point)
    hzero (hsecondEquation point)
  have hbound := surface.surface_affine_drift_potential_lower_bound data potential
    (surface.surfaceGroundStateDrift data field first)
    (surface.surfaceGroundStateDrift data 0 second) parameter firstEigenvalue secondEigenvalue
    hparameterNonnegative hparameterAtMostOne point hfirstField hsecondField
    hfirstPotential.ge hsecondPotential.ge
  have hinterpolation := surface.surfaceGroundStateDrift_logLapseInterpolation data field
    hfirst hsecond hfirstPositive hsecondPositive parameter
  change min firstEigenvalue secondEigenvalue ≤ potential point +
    surface.surfaceDivergence data
      (parameter • surface.surfaceGroundStateDrift data field first +
        (1 - parameter) • surface.surfaceGroundStateDrift data 0 second) point -
    surface.inducedMetric data point
      ((parameter • surface.surfaceGroundStateDrift data field first +
        (1 - parameter) • surface.surfaceGroundStateDrift data 0 second) point)
      ((parameter • surface.surfaceGroundStateDrift data field first +
        (1 - parameter) • surface.surfaceGroundStateDrift data 0 second) point) at hbound
  rw [← hinterpolation] at hbound
  have hscaled : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other ((parameter • field) other)) point :=
    (show ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun _ : S => parameter) point from
      contMDiffAt_const).smul_section hfield.contMDiffAt
  rw [surface.surfaceGroundStateDrift_identity data potential (parameter • field)
    (logLapseInterpolation_contMDiff hfirst hsecond hfirstPositive hsecondPositive
      parameter).contMDiffAt
    (logLapseInterpolation_positive first second parameter point).ne' hscaled] at hbound
  exact hbound

end

end JSPPenrose.EmbeddedSurface
