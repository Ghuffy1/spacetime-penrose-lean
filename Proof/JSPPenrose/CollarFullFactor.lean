import JSPPenrose.CollarTimeCutoffs
import JSPPenrose.CollarSurfaceLaplacianBound
import JSPPenrose.SurfaceDriftScaling
import JSPPenrose.SurfaceLaplacianAdd

/-!
The actual full collar factor is the increasing-profile factor plus a
separable terminal correction. Its value and intrinsic Laplacian have a
uniform linear bound in the lapse scale, independent of the short transition.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section
set_option maxHeartbeats 450000

open Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology Interval

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

def terminalFactorIntegral (time : ℝ) : ℝ :=
  ∫ parameter in (0 : ℝ)..time, 1 - CollarConstraint.terminalCoefficient 1 parameter

def fullHorizontalCollarFactor (first second initial : S → ℝ)
    (terminal length scale time : ℝ) (point : S) : ℝ :=
  (-scale) * ∫ parameter in (0 : ℝ)..time,
    logLapseInterpolation first second (CollarConstraint.driftCutoff parameter) point *
      CollarConstraint.fullCoefficient (initial point) terminal length parameter

theorem fullCollar_integrand_identity (first second initial : S → ℝ)
    (terminal length time : ℝ) (point : S)
    (hlength : 0 < length) (hlengthSmall : length < 1 / 2)
    (hsecondPositive : ∀ point, 0 < second point) :
    logLapseInterpolation first second (CollarConstraint.driftCutoff time) point *
        CollarConstraint.fullCoefficient (initial point) terminal length time =
      surfaceCollarProfile first second initial terminal
          (CollarConstraint.driftCutoff time, CollarConstraint.initialCoefficientCutoff length time) point -
        terminal * second point * (1 - CollarConstraint.terminalCoefficient 1 time) := by
  change logLapseInterpolation first second (CollarConstraint.driftCutoff time) point *
      CollarConstraint.fullCoefficient (initial point) terminal length time =
    logLapseInterpolation first second (CollarConstraint.driftCutoff time) point *
      CollarConstraint.initialCoefficient (initial point) terminal length time -
        terminal * second point * (1 - CollarConstraint.terminalCoefficient 1 time)
  rw [CollarConstraint.coefficientTail_compatible (initial point) terminal length time hlength hlengthSmall]
  by_cases htail : CollarConstraint.terminalCoefficient 1 time = 1
  · simp only [htail, sub_self, mul_zero, sub_zero]
  · rw [CollarConstraint.drift_vanishes_where_tail_changes time htail,
      logLapseInterpolation_zero first second hsecondPositive]
    ring

theorem terminalFactorIntegral_bounds (time : ℝ) (htime : time ∈ Icc (0 : ℝ) 1) :
    0 ≤ terminalFactorIntegral time ∧ terminalFactorIntegral time ≤ 1 := by
  have hbound (parameter : ℝ) : 0 ≤ 1 - CollarConstraint.terminalCoefficient 1 parameter ∧
      1 - CollarConstraint.terminalCoefficient 1 parameter ≤ 1 := by
    have hlower := Real.smoothTransition.nonneg ((7 / 8 - parameter) * 4)
    have hupper := Real.smoothTransition.le_one ((7 / 8 - parameter) * 4)
    change 0 ≤ 1 - (1 * Real.smoothTransition ((7 / 8 - parameter) * 4)) ∧
      1 - (1 * Real.smoothTransition ((7 / 8 - parameter) * 4)) ≤ 1
    constructor <;> nlinarith only [hlower, hupper]
  have hintegrable := ((continuous_const (y := (1:ℝ))).sub
    (CollarConstraint.terminalCoefficient_smooth 1).continuous).intervalIntegrable (μ:=volume) 0 time
  have hnonnegative := intervalIntegral.integral_nonneg_of_forall (μ:=volume) htime.1 (fun parameter => (hbound parameter).1)
  have hupper := intervalIntegral.integral_mono (g := fun _ : ℝ => 1) htime.1 hintegrable
    (continuous_const.intervalIntegrable 0 time) (fun parameter => (hbound parameter).2)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hupper
  exact ⟨hnonnegative, hupper.trans htime.2⟩

theorem fullHorizontalCollarFactor_eq (first second initial : S → ℝ)
    (terminal length scale time : ℝ) (hlength : 0 < length) (hlengthSmall : length < 1 / 2)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point) :
    fullHorizontalCollarFactor first second initial terminal length scale time =
      surfaceHorizontalCollarFactor first second initial terminal CollarConstraint.driftCutoff
          (CollarConstraint.initialCoefficientCutoff length) scale time +
        (scale * terminal * terminalFactorIntegral time) • second := by
  funext point
  have hmap : Continuous (fun t : ℝ => (CollarConstraint.driftCutoff t,point)) :=
    CollarConstraint.driftCutoff_smooth.continuous.prodMk continuous_const
  have hlapse := (logLapseInterpolation_joint_contMDiff hfirst hsecond hfirstPositive hsecondPositive).continuous.comp hmap
  simp only [Function.comp_def] at hlapse
  have hinitial : Continuous (fun parameter : ℝ =>
      surfaceCollarProfile first second initial terminal
        (CollarConstraint.driftCutoff parameter, CollarConstraint.initialCoefficientCutoff length parameter) point) :=
    hlapse.mul ((continuous_const (y := initial point)).add
      ((CollarConstraint.initialCoefficientCutoff_smooth length).continuous.mul (continuous_const (y := terminal - initial point))))
  have htail : Continuous (fun parameter : ℝ =>
      terminal * second point * (1 - CollarConstraint.terminalCoefficient 1 parameter)) :=
    continuous_const.mul (continuous_const.sub (CollarConstraint.terminalCoefficient_smooth 1).continuous)
  have hrewrite : (fun parameter =>
      logLapseInterpolation first second (CollarConstraint.driftCutoff parameter) point *
        CollarConstraint.fullCoefficient (initial point) terminal length parameter) =
      (fun parameter => surfaceCollarProfile first second initial terminal
        (CollarConstraint.driftCutoff parameter, CollarConstraint.initialCoefficientCutoff length parameter) point -
          terminal * second point * (1 - CollarConstraint.terminalCoefficient 1 parameter)) :=
    funext (fun parameter => fullCollar_integrand_identity first second initial terminal length parameter
      point hlength hlengthSmall hsecondPositive)
  change (-scale) * (∫ parameter in (0 : ℝ)..time,
      logLapseInterpolation first second (CollarConstraint.driftCutoff parameter) point *
        CollarConstraint.fullCoefficient (initial point) terminal length parameter) = _
  rw [hrewrite, intervalIntegral.integral_sub (hinitial.intervalIntegrable 0 time)
    (htail.intervalIntegrable 0 time), intervalIntegral.integral_const_mul]
  change (-scale) * ((∫ parameter in (0 : ℝ)..time,
      surfaceCollarProfile first second initial terminal
        (CollarConstraint.driftCutoff parameter, CollarConstraint.initialCoefficientCutoff length parameter) point) -
      terminal * second point * terminalFactorIntegral time) = _
  simp only [surfaceHorizontalCollarFactor, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem fullHorizontalCollarFactor_smooth (first second initial : S → ℝ)
    (terminal length scale time : ℝ) (hlength : 0 < length) (hlengthSmall : length < 1 / 2)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fullHorizontalCollarFactor first second initial terminal length scale time) := by
  rw [fullHorizontalCollarFactor_eq first second initial terminal length scale time
    hlength hlengthSmall hfirst hsecond hfirstPositive hsecondPositive]
  apply ContMDiff.add
  · exact surfaceHorizontalCollarFactor_smooth first second initial terminal hfirst hsecond
      hinitial hfirstPositive hsecondPositive CollarConstraint.driftCutoff
      (CollarConstraint.initialCoefficientCutoff length) CollarConstraint.driftCutoff_smooth
      (CollarConstraint.initialCoefficientCutoff_smooth length) scale time
  · exact contMDiff_const.mul hsecond

theorem fullHorizontalCollarFactor_laplacian (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (first second initial : S → ℝ) (terminal length scale time : ℝ)
    (hlength : 0 < length) (hlengthSmall : length < 1 / 2)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (point : S) :
    surface.surfaceLaplacian data (fullHorizontalCollarFactor first second initial
        terminal length scale time) point =
      surface.surfaceLaplacian data (surfaceHorizontalCollarFactor first second initial terminal
        CollarConstraint.driftCutoff (CollarConstraint.initialCoefficientCutoff length) scale time) point +
        (scale * terminal * terminalFactorIntegral time) * surface.surfaceLaplacian data second point := by
  rw [fullHorizontalCollarFactor_eq first second initial terminal length scale time
    hlength hlengthSmall hfirst hsecond hfirstPositive hsecondPositive]
  have hbase := surfaceHorizontalCollarFactor_smooth first second initial terminal hfirst hsecond
    hinitial hfirstPositive hsecondPositive CollarConstraint.driftCutoff
    (CollarConstraint.initialCoefficientCutoff length) CollarConstraint.driftCutoff_smooth
    (CollarConstraint.initialCoefficientCutoff_smooth length) scale time
  let a := scale * terminal * terminalFactorIntegral time
  have ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (a • second) :=
    (contMDiff_const (c:=a)).mul hsecond
  exact (surface.surfaceLaplacian_add data _ _ hbase ha point).trans
    (congrArg (_ + ·) (surface.surfaceLaplacian_const_smul data a second hsecond point))

theorem exists_uniform_fullHorizontalCollarFactor_bound [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (first second initial : S → ℝ) (terminal : ℝ)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point) :
    ∃ constant : ℝ, 0 < constant ∧ ∀ length : ℝ, 0 < length → length < 1 / 2 →
      ∀ scale : ℝ, 0 ≤ scale → ∀ time ∈ Icc (0 : ℝ) 1, ∀ point : S,
        |fullHorizontalCollarFactor first second initial terminal length scale time point| ≤
          scale * constant ∧
        |surface.surfaceLaplacian data
          (fullHorizontalCollarFactor first second initial terminal length scale time) point| ≤
          scale * constant := by
  obtain ⟨base, hbase, hbaseBound⟩ := exists_uniform_surfaceCollarFactor_laplacian_bound
    surface data first second initial terminal hfirst hsecond hinitial hfirstPositive hsecondPositive
  have hsecondLaplacian : Continuous (surface.surfaceLaplacian data second) :=
    (show ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (surface.surfaceLaplacian data second) from
      fun point => surface.surfaceLaplacian_smoothAt data (hsecond.contMDiffAt (x := point))).continuous
  obtain ⟨raw, hraw⟩ := isCompact_univ.bddAbove_image
    (hsecond.continuous.abs.add hsecondLaplacian.abs).continuousOn
  let bound := |raw| + 1
  have hbound : 0 < bound := by dsimp only [bound]; positivity
  have hsecondBound (point : S) : |second point| ≤ bound ∧
      |surface.surfaceLaplacian data second point| ≤ bound := by
    have h := hraw (mem_image_of_mem (fun point => |second point| +
      |surface.surfaceLaplacian data second point|) (mem_univ point))
    have hrawAbs := le_abs_self raw
    have hfirstAbs := abs_nonneg (second point)
    have hsecondAbs := abs_nonneg (surface.surfaceLaplacian data second point)
    dsimp only [bound]
    constructor <;> linarith only [h, hrawAbs, hfirstAbs, hsecondAbs]
  refine ⟨base + |terminal| * bound, by positivity, ?_⟩
  intro length hlength hlengthSmall scale hscale time htime point
  have htimeIntegral := terminalFactorIntegral_bounds time htime
  have hbaseEstimate := hbaseBound CollarConstraint.driftCutoff
    (CollarConstraint.initialCoefficientCutoff length) CollarConstraint.driftCutoff_smooth
    (CollarConstraint.initialCoefficientCutoff_smooth length)
    (fun time _ => CollarConstraint.driftCutoff_range time)
    (fun time htime => CollarConstraint.initialCoefficientCutoff_range length time hlength htime.1)
    scale hscale time htime point
  have hscalarBound : |scale * terminal * terminalFactorIntegral time| ≤ scale * |terminal| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hscale, abs_of_nonneg htimeIntegral.1]
    have h := mul_le_mul_of_nonneg_left htimeIntegral.2 (mul_nonneg hscale (abs_nonneg terminal))
    simpa only [mul_one] using h
  have hproductBound {value : ℝ} (hvalue : |value| ≤ bound) :
      |(scale * terminal * terminalFactorIntegral time) * value| ≤ scale * (|terminal| * bound) := by
    rw [abs_mul]
    calc
      _ ≤ (scale * |terminal|) * bound :=
        mul_le_mul hscalarBound hvalue (abs_nonneg value) (mul_nonneg hscale (abs_nonneg terminal))
      _ = _ := by ring
  constructor
  · rw [fullHorizontalCollarFactor_eq first second initial terminal length scale time
      hlength hlengthSmall hfirst hsecond hfirstPositive hsecondPositive,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      _ ≤ |surfaceHorizontalCollarFactor first second initial terminal CollarConstraint.driftCutoff
        (CollarConstraint.initialCoefficientCutoff length) scale time point| +
          |(scale * terminal * terminalFactorIntegral time) * second point| := abs_add_le _ _
      _ ≤ scale * base + scale * (|terminal| * bound) :=
        add_le_add hbaseEstimate.1 (hproductBound (hsecondBound point).1)
      _ = _ := by ring
  · rw [fullHorizontalCollarFactor_laplacian surface data first second initial terminal length
      scale time hlength hlengthSmall hfirst hsecond hinitial hfirstPositive hsecondPositive point]
    calc
      _ ≤ |surface.surfaceLaplacian data (surfaceHorizontalCollarFactor first second initial
          terminal CollarConstraint.driftCutoff (CollarConstraint.initialCoefficientCutoff length)
          scale time) point| +
        |(scale * terminal * terminalFactorIntegral time) * surface.surfaceLaplacian data second point| :=
          abs_add_le _ _
      _ ≤ scale * base + scale * (|terminal| * bound) :=
        add_le_add hbaseEstimate.2 (hproductBound (hsecondBound point).2)
      _ = _ := by ring

end

end JSPPenrose.EmbeddedSurface
