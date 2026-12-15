import JSPPenrose.StaticSlice
import JSPPenrose.PlaneADM

/-! The exact conformal metric on the static tail as a smooth inverse-radius profile. -/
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


variable {B C t m R ε r : ℝ} {x : E}

variable {s : ℝ} {g k : TensorField}


def repairedMetric (m R ε : ℝ) : TensorField := fun z =>
  (1+ε/(‖z‖+R))^4 • staticMetric m z

def tailAmplitude (m R ε t : ℝ) (z : E) :=
  potentialAt m ‖z‖ + ε/(‖z‖+R*t) * (1+t * potentialAt m ‖z‖)

def tailProfile (m R ε t : ℝ) (z : E) : CovariantTensor :=
  (tailAmplitude m R ε t z * metricSlope (t * tailAmplitude m R ε t z)) • 1

theorem tailAmplitude_smooth (m R ε : ℝ) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (tailAmplitude m R ε)) (0,x) := by
  have hn : ContDiffAt ℝ ∞ (fun w : ℝ × E => ‖w.2‖) (0,x) :=
    contDiffAt_snd.norm ℝ hx
  have hp : ContDiffAt ℝ ∞ (fun w : ℝ × E => potentialAt m ‖w.2‖) (0,x) :=
    contDiffAt_const.mul (hn.inv (norm_ne_zero_iff.mpr hx))
  exact hp.add ((contDiffAt_const.div (hn.add (contDiffAt_const.mul contDiffAt_fst))
    (by change ‖x‖ + R*0 ≠ 0; simp [hx])).mul (contDiffAt_const.add (contDiffAt_fst.mul hp)))

theorem tailProfile_smooth (m R ε : ℝ) : SmoothProfile (tailProfile m R ε) := by
  intro z hz
  have ha := tailAmplitude_smooth m R ε hz
  have hh : ContDiffAt ℝ ∞ (fun w : ℝ × E =>
      w.1 * tailAmplitude m R ε w.1 w.2) (0,z) := contDiffAt_fst.mul ha
  exact (ha.mul (metricSlope_smooth.contDiffAt.comp (0,z) hh)).smul contDiffAt_const

theorem tailAmplitude_value (m R ε : ℝ) (ht : 0 < t) (z : E) :
    (1+ε/(‖t⁻¹ • z‖+R)) * (1 + potentialAt m ‖t⁻¹ • z‖) =
      1 + t * tailAmplitude m R ε t z := by
  rw [norm_undo ht,tailAmplitude,potentialAt,potentialAt,inv_div,
    show ‖z‖/t+R = (‖z‖+R*t)/t from by field_simp,div_div_eq_mul_div]
  ring

end JSPPenrose.RestCorrection
