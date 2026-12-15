import JSPPenrose.EndJetShift
import JSPPenrose.EndJetForms
import JSPPenrose.TwistEquations
import JSPPenrose.FlowChartMetric

/-! The intrinsic stationary shift equation in the original asymptotic coordinate chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.EndJet
open SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 155000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
variable {x y z v w : E} {r t s ε A C : ℝ}
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {F : E → P}


open Asymptotics
local notation "𝓕" => cocompact SpatialPoint
variable {f : E → G} {a b : E → ℝ}

open AsymptoticEnd Matrix
open scoped Matrix.Norms.Elementwise
variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {e : AsymptoticEnd X}
  {R : Potentials d}

local notation "B" => Develop.Form SpatialPoint
variable {c : SmoothCoordinateChart X}
open SmoothInitialData


def pairField (c : SmoothCoordinateChart X) (R : Potentials d) (z : E) : P :=
  (R.u (c.chart.symm z), c.vectorInCoordinates R.Y z)

lemma pair_smooth (R : Potentials d) (hz : z ∈ c.chart.target) :
    ContDiffAt ℝ ∞ (pairField c R) z := by
  have hs : ContDiffAt ℝ ∞ (R.u ∘ c.chart.symm) z := contMDiffAt_iff_contDiffAt.mp
    ((R.lapse _).comp z (c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds hz)))
  exact hs.prodMk (coord_smooth c R.shift hz)

lemma frame_equation (R : Potentials d) (hz : z ∈ c.chart.target) (v : E) :
    d.connection (SmoothFlow.frame c v) (c.chart.symm z) (R.Y (c.chart.symm z)) =
      d.connection R.Y (c.chart.symm z) (c.inverseDifferential z v) -
        c.inverseDifferential z (D (c.vectorInCoordinates R.Y) z v) := by
  have ht := d.connection_torsion_free ((R.shift (c.chart.symm z)).mdifferentiableAt (by simp))
    ((frame_reg c v (c.chart.map_target hz)).mdifferentiableAt (by simp))
  rw [frame_at c v hz,frame_bracket c R.shift v hz] at ht
  rw [sub_eq_iff_eq_add.mp ht]
  abel

lemma chart_first (H : Twist.Equations R) (hz : z ∈ c.chart.target) :
    First (pairField c R) (form c d) (tensorForm c d) z := by
  intro v w
  have hp := c.chart.map_target hz
  have ht := d.connection_metricDerivative_zero (R.Y (c.chart.symm z))
    ((frame_reg c v hp).mdifferentiableAt (by simp))
    ((frame_reg c w hp).mdifferentiableAt (by simp))
  unfold tensorDerivativeOnFields at ht
  rw [frame_equation R hz v,frame_equation R hz w,
    frame_at c v hz,frame_at c w hz,map_sub,sub_apply,map_sub] at ht
  have he := H.first (c.chart.symm z) (c.inverseDifferential z v) (c.inverseDifferential z w)
  change D (form c d) z (c.vectorInCoordinates R.Y z) v w +
    form c d z (D (c.vectorInCoordinates R.Y) z v) w +
    form c d z (D (c.vectorInCoordinates R.Y) z w) v +
    2 * (R.u (c.chart.symm z) * tensorForm c d z v w) = 0
  rw [form_deriv c d hz,form_at,form_at,tensor_at,d.metric.symm _
    (c.inverseDifferential z (D (c.vectorInCoordinates R.Y) z w))]
  linarith only [ht,he]

lemma coefficients (hd : e.HasRequiredDecay d) (R : Potentials d) :
    Coefficients (pairField e.toSmoothCoordinateChart R)
      (form e.toSmoothCoordinateChart d) (tensorForm e.toSmoothCoordinateChart d) := by
  exact ⟨(Twist.far_target e).mono fun _ h => (pair_smooth R h).of_le (by simp),
    (Twist.far_target e).mono fun _ h => (form_smooth _ _ h).of_le (by simp),
    (Twist.far_target e).mono fun _ h => (tensor_smooth h).differentiableAt (by simp),
    (form_regular hd).2,form_second hd,(tensor_rates hd).1,(tensor_rates hd).2⟩

lemma shift_control (hd : e.HasRequiredDecay d) (H : Twist.Equations R) :
    D (D (e.toSmoothCoordinateChart.vectorInCoordinates R.Y)) =o[𝓕]
      target (pairField e.toSmoothCoordinateChart R) :=
  (coefficients hd R).second_shift (form_regular hd).1
    ((Twist.far_target e).mono fun _ h => chart_first H h)

end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
