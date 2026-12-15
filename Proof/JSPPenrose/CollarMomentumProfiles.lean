import JSPPenrose.CollarJointProfiles
import JSPPenrose.SurfaceDriftScaling
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
The normal remainder and tangential momentum vector of the concrete collar
profiles, expressed in the fixed reference surface metric.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

def collarNormalRemainder (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second : S → ℝ) (time : ℝ) (point : S) : ℝ :=
  CollarConstraint.driftCutoff time * surface.surfaceDivergence data field point +
    2 * surface.inducedMetric data point (CollarConstraint.driftCutoff time • field point)
      (surface.surfaceLogarithmicGradient data
        (logLapseInterpolation first second (CollarConstraint.driftCutoff time)) point)

def collarNormalMomentum (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ)
    (terminal height length regularizer scale time : ℝ) (point : S) : ℝ :=
  Real.exp (-2 * collarFactor first second initial terminal length scale (point, time)) *
      collarNormalRemainder surface data field first second time point -
    2 * (deriv (CollarConstraint.fullCoefficient (initial point) terminal length) time +
      CollarConstraint.fullCorrection terminal height length regularizer time *
        collarCoefficient initial terminal length (point, time)) /
      collarLapse first second scale (point, time)

def collarTangentialMomentumVector (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ)
    (terminal length scale time : ℝ) (point : S) : SurfaceTangent point :=
  (deriv CollarConstraint.driftCutoff time / collarLapse first second scale (point, time)) • field point -
    (2 * collarCoefficient initial terminal length (point, time)) •
      (CollarConstraint.driftCutoff time • field point) -
    (2 : ℝ) • surface.surfaceGradient data (fun other => collarCoefficient initial terminal length (other, time)) point

def collarTangentialMomentumSize (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ)
    (terminal length scale time : ℝ) (point : S) : ℝ :=
  Real.exp (-collarFactor first second initial terminal length scale (point, time)) *
    Real.sqrt (surface.inducedMetric data point
      (collarTangentialMomentumVector surface data field first second initial terminal length scale time point)
      (collarTangentialMomentumVector surface data field first second initial terminal length scale time point))

theorem collarCoefficient_spatial_gradient (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (initial : S → ℝ) (terminal length time : ℝ)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial) (point : S) :
    surface.surfaceGradient data (fun other => collarCoefficient initial terminal length (other, time)) point =
      (CollarConstraint.terminalCoefficient 1 time *
        (1 - CollarConstraint.initialCoefficientCutoff length time)) •
          surface.surfaceGradient data initial point := by
  have hfunction : (fun other : S => collarCoefficient initial terminal length (other, time)) =
      (fun other =>
        (CollarConstraint.terminalCoefficient 1 time *
          (1 - CollarConstraint.initialCoefficientCutoff length time)) * initial other +
        (CollarConstraint.terminalCoefficient 1 time *
          CollarConstraint.initialCoefficientCutoff length time) * terminal) := by
    funext other
    dsimp only [collarCoefficient, CollarConstraint.fullCoefficient,
      CollarConstraint.initialCoefficient, CollarConstraint.initialCoefficientCutoff]
    ring
  rw [hfunction, surface.surfaceGradient_real_linear_combination data initial (fun _ => terminal) _ _ point
    (hinitial.mdifferentiableAt (by simp)) mdifferentiableAt_const]
  have hzero : surface.surfaceGradient data (fun _ : S => terminal) point = 0 :=
    (surface.surfaceGradient_eq_zero_iff data _ point).mpr (mvfderiv_const terminal)
  rw [hzero, smul_zero, add_zero]

theorem collarNormalRemainder_terminal (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second : S → ℝ) (time : ℝ) (point : S)
    (htime : 1 / 2 ≤ time) :
    collarNormalRemainder surface data field first second time point = 0 := by
  simp only [collarNormalRemainder, CollarConstraint.driftCutoff_eq_zero htime,
    zero_mul, zero_smul, map_zero, zero_apply, mul_zero, add_zero]

theorem collarTangentialMomentumVector_terminal (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ)
    (terminal length scale time : ℝ) (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hlength : 0 < length) (hlengthSmall : length < 1 / 2) (htime : 1 / 2 ≤ time) (point : S) :
    collarTangentialMomentumVector surface data field first second initial terminal length scale time point = 0 := by
  have hcutoffDerivative : deriv CollarConstraint.driftCutoff time = 0 := by
    have hzero := CollarConstraint.driftCutoff_eq_zero htime
    have hminimum : IsLocalMin CollarConstraint.driftCutoff time := by
      exact Eventually.of_forall (fun other => by
        rw [hzero]
        exact (CollarConstraint.driftCutoff_range other).1)
    exact hminimum.deriv_eq_zero
  have hcoefficientCutoff : CollarConstraint.initialCoefficientCutoff length time = 1 :=
    CollarConstraint.initialCoefficientCutoff_eq_one length time hlength (hlengthSmall.trans_le htime).le
  simp only [collarTangentialMomentumVector, hcutoffDerivative, zero_div, zero_smul,
    CollarConstraint.driftCutoff_eq_zero htime, smul_zero,
    surface.collarCoefficient_spatial_gradient data initial terminal length time hinitial point,
    hcoefficientCutoff, sub_self, mul_zero]

theorem collarNormalMomentum_terminal (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ)
    (terminal height length regularizer scale time : ℝ) (point : S) (htime : 1 / 2 ≤ time) :
    collarNormalMomentum surface data field first second initial terminal height length regularizer scale time point =
      (-2 : ℝ) * (deriv (CollarConstraint.fullCoefficient (initial point) terminal length) time +
        CollarConstraint.fullCorrection terminal height length regularizer time *
          CollarConstraint.fullCoefficient (initial point) terminal length time) /
        collarLapse first second scale (point, time) := by
  rw [collarNormalMomentum, surface.collarNormalRemainder_terminal data field first second time point htime]
  simp only [mul_zero, zero_sub, collarCoefficient]
  ring

end

end JSPPenrose.EmbeddedSurface
