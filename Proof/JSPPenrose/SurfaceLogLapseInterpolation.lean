module

public import JSPPenrose.SurfaceGroundState
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
Positive logarithmic interpolation of two lapse functions on a surface.
Its logarithmic gradient gives the affine interpolation of the corresponding
ground-state drifts when the original drift is interpolated linearly.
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

def logLapseInterpolation (first second : S → ℝ) (parameter : ℝ) (point : S) : ℝ :=
  Real.exp (parameter * Real.log (first point) + (1 - parameter) * Real.log (second point))

theorem logLapseInterpolation_positive (first second : S → ℝ) (parameter : ℝ) (point : S) :
    0 < logLapseInterpolation first second parameter point := Real.exp_pos _

theorem logLapseInterpolation_zero (first second : S → ℝ) (hsecond : ∀ point, 0 < second point) :
    logLapseInterpolation first second 0 = second := by
  funext point
  simp only [logLapseInterpolation, zero_mul, sub_zero, one_mul, zero_add, Real.exp_log (hsecond point)]

theorem logLapseInterpolation_one (first second : S → ℝ) (hfirst : ∀ point, 0 < first point) :
    logLapseInterpolation first second 1 = first := by
  funext point
  simp only [logLapseInterpolation, one_mul, sub_self, zero_mul, add_zero, Real.exp_log (hfirst point)]

theorem logLapseInterpolation_log (first second : S → ℝ) (parameter : ℝ) (point : S) :
    Real.log (logLapseInterpolation first second parameter point) =
      parameter * Real.log (first point) + (1 - parameter) * Real.log (second point) :=
  Real.log_exp _

theorem surface_log_contMDiff {function : S → ℝ}
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function) (hnonzero : ∀ point, function point ≠ 0) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ function) := by
  intro point
  exact (Real.contDiffAt_log.mpr (hnonzero point)).comp_contMDiffAt hfunction.contMDiffAt

theorem logLapseInterpolation_contMDiff {first second : S → ℝ}
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (parameter : ℝ) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (logLapseInterpolation first second parameter) := by
  have hlogFirst := surface_log_contMDiff hfirst (fun point => (hfirstPositive point).ne')
  have hlogSecond := surface_log_contMDiff hsecond (fun point => (hsecondPositive point).ne')
  exact Real.contDiff_exp.comp_contMDiff
    ((contMDiff_const.mul hlogFirst).add (contMDiff_const.mul hlogSecond))

theorem logLapseInterpolation_joint_contMDiff {first second : S → ℝ}
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun pair : ℝ × S => logLapseInterpolation first second pair.1 pair.2) := by
  have hlogFirst := (surface_log_contMDiff hfirst (fun point => (hfirstPositive point).ne')).comp
    (contMDiff_snd : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 2) ∞ (@Prod.snd ℝ S))
  have hlogSecond := (surface_log_contMDiff hsecond (fun point => (hsecondPositive point).ne')).comp
    (contMDiff_snd : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 2) ∞ (@Prod.snd ℝ S))
  have hparameter : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ (@Prod.fst ℝ S) :=
    contMDiff_fst
  exact Real.contDiff_exp.comp_contMDiff
    ((hparameter.mul hlogFirst).add ((contMDiff_const.sub hparameter).mul hlogSecond))

theorem surfaceGradient_real_comp (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (scalar : ℝ → ℝ) (function : S → ℝ) (point : S)
    (hscalar : DifferentiableAt ℝ scalar (function point))
    (hfunction : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) function point) :
    surface.surfaceGradient data (scalar ∘ function) point =
      deriv scalar (function point) • surface.surfaceGradient data function point := by
  have hderivative : mvfderiv (I := 𝓡 2) (scalar ∘ function) point =
      deriv scalar (function point) • mvfderiv (I := 𝓡 2) function point := by
    ext vector
    have hchain := mvfderiv_comp_apply point hscalar.mdifferentiableAt hfunction vector
    rw [mvfderiv_eq_fderiv (f := scalar)] at hchain
    change mvfderiv (I := 𝓡 2) (scalar ∘ function) point vector =
      fderiv ℝ scalar (function point) (mvfderiv (I := 𝓡 2) function point vector) at hchain
    simpa only [fderiv_eq_deriv_mul, smul_apply, smul_eq_mul] using hchain
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  unfold surfaceGradient
  rw [hderivative, map_smul]

theorem surfaceGradient_real_linear_combination (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (first second : S → ℝ) (left right : ℝ) (point : S)
    (hfirst : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) first point)
    (hsecond : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) second point) :
    surface.surfaceGradient data (fun other => left * first other + right * second other) point =
      left • surface.surfaceGradient data first point + right • surface.surfaceGradient data second point := by
  have hderivative :
      mvfderiv (I := 𝓡 2) (fun other => left * first other + right * second other) point =
        left • mvfderiv (I := 𝓡 2) first point + right • mvfderiv (I := 𝓡 2) second point := by
    change mvfderiv (I := 𝓡 2)
      ((fun _ : S => left) * first + (fun _ : S => right) * second) point = _
    rw [mvfderiv_add (mdifferentiableAt_const.mul hfirst) (mdifferentiableAt_const.mul hsecond),
      mvfderiv_mul mdifferentiableAt_const hfirst,
      mvfderiv_mul mdifferentiableAt_const hsecond,
      mvfderiv_const left, mvfderiv_const right]
    simp only [smul_zero, add_zero]
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  unfold surfaceGradient
  rw [hderivative, map_add, map_smul, map_smul]

theorem surfaceGradient_log (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : S → ℝ) (point : S)
    (hfunction : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) function point)
    (hnonzero : function point ≠ 0) :
    surface.surfaceGradient data (Real.log ∘ function) point =
      surface.surfaceLogarithmicGradient data function point := by
  rw [surface.surfaceGradient_real_comp data Real.log function point
    (Real.differentiableAt_log hnonzero) hfunction, Real.deriv_log]
  rfl

theorem logarithmicGradient_logLapseInterpolation (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {first second : S → ℝ}
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (parameter : ℝ) (point : S) :
    surface.surfaceLogarithmicGradient data (logLapseInterpolation first second parameter) point =
      parameter • surface.surfaceLogarithmicGradient data first point +
        (1 - parameter) • surface.surfaceLogarithmicGradient data second point := by
  have hfamily := logLapseInterpolation_contMDiff hfirst hsecond hfirstPositive hsecondPositive parameter
  have hlogFirst := surface_log_contMDiff hfirst (fun other => (hfirstPositive other).ne')
  have hlogSecond := surface_log_contMDiff hsecond (fun other => (hsecondPositive other).ne')
  rw [← surface.surfaceGradient_log data _ point (hfamily.mdifferentiableAt (by simp))
    (logLapseInterpolation_positive first second parameter point).ne']
  have hlog : Real.log ∘ logLapseInterpolation first second parameter =
      (fun other => parameter * Real.log (first other) + (1 - parameter) * Real.log (second other)) :=
    funext (logLapseInterpolation_log first second parameter)
  rw [hlog]
  change surface.surfaceGradient data
    (fun other => parameter * (Real.log ∘ first) other +
      (1 - parameter) * (Real.log ∘ second) other) point = _
  rw [surface.surfaceGradient_real_linear_combination data _ _ parameter (1 - parameter) point
    (hlogFirst.mdifferentiableAt (by simp)) (hlogSecond.mdifferentiableAt (by simp)),
    surface.surfaceGradient_log data first point (hfirst.mdifferentiableAt (by simp)) (hfirstPositive point).ne',
    surface.surfaceGradient_log data second point (hsecond.mdifferentiableAt (by simp)) (hsecondPositive point).ne']

theorem surfaceGroundStateDrift_logLapseInterpolation (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (field : SurfaceVectorField S) {first second : S → ℝ}
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (parameter : ℝ) :
    surface.surfaceGroundStateDrift data (parameter • field) (logLapseInterpolation first second parameter) =
      parameter • surface.surfaceGroundStateDrift data field first +
        (1 - parameter) • surface.surfaceGroundStateDrift data 0 second := by
  funext point
  change parameter • field point -
      surface.surfaceLogarithmicGradient data (logLapseInterpolation first second parameter) point = _
  rw [surface.logarithmicGradient_logLapseInterpolation data hfirst hsecond hfirstPositive hsecondPositive]
  simp only [surfaceGroundStateDrift, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply,
    zero_sub, smul_sub, smul_neg]
  abel

end

end JSPPenrose.EmbeddedSurface
