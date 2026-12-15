import JSPPenrose.IsotropicCoefficients

/-! Regularity of the plane fields and their scaled profiles. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative


variable (b : Boost)

variable {t : ℝ} {x : E}

theorem Boost.scaled_metric_smooth (hx : x ≠ 0) (ht : 0 ≤ t) :
    ContDiffAt ℝ ∞ (Function.uncurry b.scaledMetric) (t,x) := by
  have h := (b.scale_smooth hx).comp (t,x) contDiffAt_snd
  have hs : ContDiffAt ℝ ∞ (fun z : ℝ × E => z.1*b.scale z.2) (t,x) :=
    contDiffAt_fst.mul h
  have h₁ := metricSlope_smooth.contDiffAt.comp (t,x) hs
  have h₂ := (tiltSlope_smooth (mul_nonneg ht (b.scale_nonneg x))).comp (t,x) hs
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  exact h.mul ((h₁.mul contDiffAt_const).add ((h₂.mul contDiffAt_const).mul contDiffAt_const))

theorem Boost.scaled_form_smooth (hx : x ≠ 0) (ht : 0 ≤ t) (hu : t*b.scale x < 1) :
    ContDiffAt ℝ ∞ (Function.uncurry b.scaledK) (t,x) := by
  have hs : ContDiffAt ℝ ∞ (fun z : ℝ × E => z.1*b.scale z.2) (t,x) :=
    by
      have hk := (b.scale_smooth hx).comp (t,x) contDiffAt_snd
      exact contDiffAt_fst.mul hk
  have h₀ := mul_nonneg ht (b.scale_nonneg x)
  have h₁ := (b.normal_smooth h₀ hu).comp (t,x) hs
  have h₂ := (((b.radius_smooth hx).inv (b.radius_pos hx).ne').pow 3).comp (t,x) contDiffAt_snd
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  exact ((contDiffAt_const.mul h₁).mul h₂).mul
    ((b.terms_smooth (x := x) h₀ hu i j).comp (f := fun z : ℝ × E => (z.1*b.scale z.2,z.2)) (t,x) (hs.prodMk contDiffAt_snd))

theorem Boost.metric_smooth (hx : x ≠ 0) : ContDiffAt ℝ ∞ b.planeMetric x := by
  have hs := b.scale_smooth hx
  have h₁ := factor_smooth.contDiffAt.comp x hs
  have h₂ := (lapse_smooth (b.scale_nonneg x)).comp x hs
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  exact (h₁.mul contDiffAt_const).add
    (((h₁.sub (h₂.pow 2)).mul contDiffAt_const).mul contDiffAt_const)

theorem Boost.form_smooth (hx : x ≠ 0) (hu : b.scale x < 1) : ContDiffAt ℝ ∞ b.planeK x := by
  have hs := b.scale_smooth hx
  have h₀ := b.scale_nonneg x
  have h₁ := (b.normal_smooth h₀ hu).comp x hs
  have h₂ := ((b.radius_smooth hx).inv (b.radius_pos hx).ne').pow 3
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  exact ((contDiffAt_const.mul h₁).mul h₂).mul
    ((b.terms_smooth (x := x) h₀ hu i j).comp (f := fun y => (b.scale y,y)) x (hs.prodMk contDiffAt_id))

end JSPPenrose.RestCorrection
