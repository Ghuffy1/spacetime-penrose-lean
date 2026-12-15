import JSPPenrose.SegmentDensity
import JSPPenrose.SegmentScale
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The pushforward along one half of a segment, with bounded Jacobian and a smooth extension in time. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
namespace JSPPenrose.RestCorrection.Density
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable (D : Density) (t : ℝ) (y x : E)

def tip : E := x + stretch t • (y-x)

def kernel : ℝ := stretch t ^ 3 * D (x,tip t y x)

def push : ℝ := ∫ x, D.kernel t y x

theorem kernel_zero (h : x ∉ Prod.fst '' tsupport D.fn) : D.kernel t y x = 0 := by
  rw [kernel,D.vanishes h,mul_zero]

theorem kernel_smooth : ContDiff ℝ ∞ (fun p : (ℝ × E) × E => D.kernel p.1.1 p.1.2 p.2) := by
  unfold kernel tip
  exact ((smooth_stretch.comp (contDiff_fst.comp contDiff_fst)).pow 3).mul
    (D.smooth.comp (contDiff_snd.prodMk (contDiff_snd.add
      ((smooth_stretch.comp (contDiff_fst.comp contDiff_fst)).smul
        ((contDiff_snd.comp contDiff_fst).sub contDiff_snd)))))

theorem kernel_test : ContDiff ℝ ∞ (D.kernel t y) := by
  simpa only [Function.comp_def,id_eq] using D.kernel_smooth.comp (contDiff_const.prodMk contDiff_id :
    ContDiff ℝ ∞ (fun x : E => ((t,y),x)))

theorem kernel_compact : HasCompactSupport (D.kernel t y) :=
  HasCompactSupport.intro D.first_support fun x => D.kernel_zero t y x

theorem integrable : Integrable (D.kernel t y) :=
  (D.kernel_test t y).continuous.integrable_of_hasCompactSupport (D.kernel_compact t y)

theorem smooth_push : ContDiff ℝ ∞ (fun p : ℝ × E => D.push p.1 p.2) := by
  exact smooth_compact_integral (F := fun p : ℝ × E => D.kernel p.1 p.2)
    D.kernel_smooth D.first_support fun p x => D.kernel_zero p.1 p.2 x

theorem smooth_at_time : ContDiff ℝ ∞ (D.push t) := by
  simpa only [Function.comp_def,id_eq] using D.smooth_push.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun z : E => (t,z)))

theorem smooth_at_position : ContDiff ℝ ∞ (fun s => D.push s y) := by
  simpa only [Function.comp_def,id_eq] using D.smooth_push.comp (contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞ (fun s : ℝ => (s,y)))

theorem push_start : D.push 0 y = ∫ x, D (x,y) := by
  simp [push,kernel,tip,stretch]

theorem tip_mid : tip (1/2) y x = (2:ℝ) • y - x := by
  rw [tip,stretch_formula le_rfl]
  module

theorem push_mid : D.push (1/2) y = D.flip.push (1/2) y := by
  unfold push
  rw [← integral_sub_left_eq_self (D.flip.kernel (1/2) y) volume ((2:ℝ) • y)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [kernel,flip,Prod.swap_prod_mk,tip_mid,sub_sub_cancel]

end JSPPenrose.RestCorrection.Density
