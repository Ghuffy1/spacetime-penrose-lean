import JSPPenrose.CollarFullFactor
import JSPPenrose.SurfaceTimePrimitive
import JSPPenrose.ProductCollarForms

/-!
The concrete collar data are smooth jointly on the native surface-time product.
The horizontal factor is the actual time primitive and obeys its prescribed
evolution equation. Its initial value and terminal constant region are retained.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section
set_option maxHeartbeats 575000

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology Interval

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

def collarLapse (first second : S → ℝ) (scale : ℝ) (pair : S × ℝ) : ℝ :=
  scale * logLapseInterpolation first second (CollarConstraint.driftCutoff pair.2) pair.1

def collarCoefficient (initial : S → ℝ) (terminal length : ℝ) (pair : S × ℝ) : ℝ :=
  CollarConstraint.fullCoefficient (initial pair.1) terminal length pair.2

def collarFactor (first second initial : S → ℝ) (terminal length scale : ℝ) (pair : S × ℝ) : ℝ :=
  fullHorizontalCollarFactor first second initial terminal length scale pair.2 pair.1

def collarCorrection (terminal height length regularizer : ℝ) (pair : S × ℝ) : ℝ :=
  CollarConstraint.fullCorrection terminal height length regularizer pair.2

def collarDrift (field : SurfaceVectorField S) (pair : S × ℝ) : SurfaceTangent pair.1 :=
  CollarConstraint.driftCutoff pair.2 • field pair.1

omit [IsManifold (𝓡 2) ∞ S] in
theorem collarCoefficient_joint_smooth (initial : S → ℝ) (terminal length : ℝ)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial) :
    ContMDiff ProductCollar.model 𝓘(ℝ, ℝ) ∞ (collarCoefficient initial terminal length) := by
  have hbase := hinitial.comp (contMDiff_fst :
    ContMDiff ProductCollar.model (𝓡 2) ∞ (@Prod.fst S ℝ))
  have hcutoff := (CollarConstraint.initialCoefficientCutoff_smooth length).comp_contMDiff
    (contMDiff_snd : ContMDiff ProductCollar.model 𝓘(ℝ, ℝ) ∞ (@Prod.snd S ℝ))
  have htail := (CollarConstraint.terminalCoefficient_smooth 1).comp_contMDiff
    (contMDiff_snd : ContMDiff ProductCollar.model 𝓘(ℝ, ℝ) ∞ (@Prod.snd S ℝ))
  exact (hbase.add (hcutoff.mul (contMDiff_const.sub hbase))).mul htail

theorem collarLapse_joint_smooth (first second : S → ℝ) (scale : ℝ)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point) :
    ContMDiff ProductCollar.model 𝓘(ℝ, ℝ) ∞ (collarLapse first second scale) := by
  have hparameter := CollarConstraint.driftCutoff_smooth.comp_contMDiff
    (contMDiff_snd : ContMDiff ProductCollar.model 𝓘(ℝ, ℝ) ∞ (@Prod.snd S ℝ))
  have hfst : ContMDiff ProductCollar.model (𝓡 2) ∞ (@Prod.fst S ℝ) := contMDiff_fst
  have hlog := (logLapseInterpolation_joint_contMDiff hfirst hsecond
    hfirstPositive hsecondPositive).comp (hparameter.prodMk hfst)
  exact (contMDiff_const (c:=scale)).mul hlog

theorem collarLapse_positive (first second : S → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (pair : S × ℝ) : 0 < collarLapse first second scale pair :=
  mul_pos hscale (logLapseInterpolation_positive first second _ _)

omit [IsManifold (𝓡 2) ∞ S] in
theorem collarCorrection_joint_smooth (terminal height length regularizer : ℝ)
    (hterminal : 0 ≤ terminal) (hregularizer : 0 < regularizer) :
    ContMDiff ProductCollar.model 𝓘(ℝ, ℝ) ∞ (collarCorrection (S:=S) terminal height length regularizer) :=
  (CollarConstraint.fullCorrection_smooth terminal height length regularizer hterminal hregularizer).comp_contMDiff
    contMDiff_snd

theorem collarDrift_joint_smooth (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point))) :
    ContMDiff ProductCollar.model (𝓡 2).tangent ∞
      (fun pair : S × ℝ => TotalSpace.mk' SurfacePoint pair.1 (collarDrift field pair)) := by
  have hcutoff := CollarConstraint.driftCutoff_smooth.comp_contMDiff
    (contMDiff_snd : ContMDiff ProductCollar.model 𝓘(ℝ, ℝ) ∞ (@Prod.snd S ℝ))
  have hpulled := hfield.comp
    (contMDiff_fst : ContMDiff ProductCollar.model (𝓡 2) ∞ (@Prod.fst S ℝ))
  intro pair
  let trivialization := trivializationAt SurfacePoint (SurfaceTangent : S → Type _) pair.1
  have hcoordinate := (contMDiffAt_totalSpace_iff.mp (hpulled.contMDiffAt (x := pair))).2
  apply contMDiffAt_totalSpace_iff.mpr
  refine ⟨contMDiff_fst.contMDiffAt, ?_⟩
  apply (hcutoff.contMDiffAt.smul hcoordinate).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    (trivialization.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _))]
    with other hother
  change (trivialization (TotalSpace.mk' SurfacePoint other.1
      (CollarConstraint.driftCutoff other.2 • field other.1))).2 =
    CollarConstraint.driftCutoff other.2 •
      (trivialization (TotalSpace.mk' SurfacePoint other.1 (field other.1))).2
  apply (trivialization.linear ℝ hother).2

theorem collarIntegrand_joint_smooth (first second initial : S → ℝ) (terminal length : ℝ)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun pair : ℝ × S => logLapseInterpolation first second (CollarConstraint.driftCutoff pair.1) pair.2 *
        CollarConstraint.fullCoefficient (initial pair.2) terminal length pair.1) := by
  have hswap : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) ProductCollar.model ∞
      (fun pair : ℝ × S => (pair.2, pair.1)) := contMDiff_snd.prodMk contMDiff_fst
  have hlapse := (collarLapse_joint_smooth first second 1 hfirst hsecond
    hfirstPositive hsecondPositive).comp hswap
  have hcoefficient := (collarCoefficient_joint_smooth initial terminal length hinitial).comp hswap
  simpa only [Function.comp_def, collarLapse, collarCoefficient, one_mul] using! hlapse.mul hcoefficient

theorem collarFactor_joint_smooth (first second initial : S → ℝ) (terminal length scale : ℝ)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point) :
    ContMDiff ProductCollar.model 𝓘(ℝ, ℝ) ∞ (collarFactor first second initial terminal length scale) := by
  have hprimitive := surfaceTimePrimitive_joint_smooth _
    (collarIntegrand_joint_smooth first second initial terminal length hfirst hsecond hinitial
      hfirstPositive hsecondPositive)
  have hswap : ContMDiff ProductCollar.model ((𝓘(ℝ, ℝ)).prod (𝓡 2)) ∞
      (fun pair : S × ℝ => (pair.2, pair.1)) := contMDiff_snd.prodMk contMDiff_fst
  have hp := hprimitive.comp hswap
  exact (contMDiff_const (c:=-scale)).mul hp

theorem collarFactor_time_derivative (first second initial : S → ℝ) (terminal length scale : ℝ)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (point : S) (time : ℝ) :
    HasDerivAt (fun other => collarFactor first second initial terminal length scale (point, other))
      (-(collarLapse first second scale (point, time) *
        collarCoefficient initial terminal length (point, time))) time := by
  have h := (surfaceTimePrimitive_hasDerivAt _
    (collarIntegrand_joint_smooth first second initial terminal length hfirst hsecond hinitial
      hfirstPositive hsecondPositive) time point).const_mul (-scale)
  simpa only [collarFactor, fullHorizontalCollarFactor, surfaceTimePrimitive,
    collarLapse, collarCoefficient, neg_mul, mul_assoc] using h

omit [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S] in
theorem collarFactor_initial (first second initial : S → ℝ) (terminal length scale : ℝ)
    (point : S) : collarFactor first second initial terminal length scale (point, 0) = 0 := by
  simp only [collarFactor, fullHorizontalCollarFactor, intervalIntegral.integral_same, mul_zero]

omit [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S] in
theorem collarCoefficient_initial (initial : S → ℝ) (terminal length : ℝ) (point : S) :
    collarCoefficient initial terminal length (point, 0) = initial point :=
  CollarConstraint.fullCoefficient_initial _ _ _

theorem collarLapse_initial (first second : S → ℝ) (scale : ℝ)
    (hfirstPositive : ∀ point, 0 < first point) (point : S) :
    collarLapse first second scale (point, 0) = scale * first point := by
  change scale * logLapseInterpolation first second (CollarConstraint.driftCutoff 0) point = _
  rw [CollarConstraint.driftCutoff_eq_one (by norm_num),
    logLapseInterpolation_one first second hfirstPositive]

omit [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S] in
theorem collarCorrection_initial (terminal height length regularizer : ℝ)
    (hlength : 0 < length) (point : S) :
    collarCorrection terminal height length regularizer (point, 0) = 0 := by
  change CollarConstraint.fullCorrection terminal height length regularizer 0 = 0
  rw [CollarConstraint.fullCorrection_first_interval _ _ _ _ _ (by norm_num),
    CollarConstraint.initialCorrection_zero_before_half _ _ _ hlength (by positivity)]

omit [IsManifold (𝓡 2) ∞ S] in
theorem collarDrift_initial (field : SurfaceVectorField S) (point : S) :
    collarDrift field (point, 0) = field point := by
  change CollarConstraint.driftCutoff 0 • field point = field point
  rw [CollarConstraint.driftCutoff_eq_one (by norm_num), one_smul]

omit [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S] in
theorem collarCoefficient_terminal_zero (initial : S → ℝ) (terminal length : ℝ)
    (point : S) {time : ℝ} (htime : 7 / 8 ≤ time) :
    collarCoefficient initial terminal length (point, time) = 0 :=
  CollarConstraint.fullCoefficient_zero_near_end _ _ _ _ htime

omit [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S] in
theorem collarCorrection_terminal_zero (terminal height length regularizer : ℝ)
    (point : S) {time : ℝ} (htime : 7 / 8 < time) :
    collarCorrection terminal height length regularizer (point, time) = 0 :=
  CollarConstraint.fullCorrection_zero_near_end _ _ _ _ _ htime

omit [IsManifold (𝓡 2) ∞ S] in
theorem collarDrift_terminal_zero (field : SurfaceVectorField S) (point : S)
    {time : ℝ} (htime : 1 / 2 ≤ time) : collarDrift field (point, time) = 0 := by
  change CollarConstraint.driftCutoff time • field point = 0
  rw [CollarConstraint.driftCutoff_eq_zero htime, zero_smul]

theorem collarLapse_terminal (first second : S → ℝ) (scale : ℝ)
    (hsecondPositive : ∀ point, 0 < second point) (point : S)
    {time : ℝ} (htime : 1 / 2 ≤ time) :
    collarLapse first second scale (point, time) = scale * second point := by
  change scale * logLapseInterpolation first second (CollarConstraint.driftCutoff time) point = _
  rw [CollarConstraint.driftCutoff_eq_zero htime,
    logLapseInterpolation_zero first second hsecondPositive]

theorem collarFactor_constant_after_terminal (first second initial : S → ℝ)
    (terminal length scale : ℝ)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (point : S) {time : ℝ} (htime : 7 / 8 ≤ time) :
    collarFactor first second initial terminal length scale (point, time) =
      collarFactor first second initial terminal length scale (point, 7 / 8) := by
  let integrand := fun parameter : ℝ =>
    logLapseInterpolation first second (CollarConstraint.driftCutoff parameter) point *
      CollarConstraint.fullCoefficient (initial point) terminal length parameter
  have hmap : Continuous (fun t : ℝ => (t,point)) := continuous_id.prodMk continuous_const
  have hcontinuous := (collarIntegrand_joint_smooth first second initial terminal length hfirst hsecond hinitial
      hfirstPositive hsecondPositive).continuous.comp hmap
  change Continuous integrand at hcontinuous
  have htail : (∫ parameter in (7 / 8 : ℝ)..time, integrand parameter) = 0 := by
    calc
      _ = ∫ _parameter in (7 / 8 : ℝ)..time, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro parameter hparameter
        rw [uIcc_of_le htime] at hparameter
        change _ * CollarConstraint.fullCoefficient (initial point) terminal length parameter = 0
        rw [CollarConstraint.fullCoefficient_zero_near_end _ _ _ _ hparameter.1, mul_zero]
      _ = 0 := intervalIntegral.integral_zero
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (f := integrand) (a := (0 : ℝ)) (b := 7 / 8) (c := time)
    (hcontinuous.intervalIntegrable 0 (7 / 8)) (hcontinuous.intervalIntegrable (7 / 8) time)
  rw [htail, add_zero] at hsplit
  exact congrArg (fun value : ℝ => -scale * value) hsplit.symm

end

end JSPPenrose.EmbeddedSurface
