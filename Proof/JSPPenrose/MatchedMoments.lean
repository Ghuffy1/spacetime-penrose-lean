import JSPPenrose.MomentEnvelope
import JSPPenrose.MomentScaling

/-! Integrable differences of linear constraint densities with matching total charges give subcritical errors in the scaled annulus. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

structure Matched (H L : Field) : Prop where
  metric : Regular H
  curvature : Regular L
  symmetric : Symmetric L
  energy : Integrable (linearScalar H)
  momentum : ∀ i, Integrable (linearMomentum L i)
  energy_zero : (∫ x, linearScalar H x) = 0
  momentum_zero : ∀ i, (∫ x, linearMomentum L i x) = 0

variable {H L : Field} (m : Matched H L)

def Matched.scalar (m : Matched H L) (R : ℝ) : Source :=
  scalarSource (zoom R 1 H) (m.metric.zoomed R 1)

def Matched.vector (m : Matched H L) (R : ℝ) (i : I) : Source :=
  vectorSource (zoom R R L) (m.curvature.zoomed R R) i

theorem test_vanish {w f : E → ℝ} (hw : Continuous w) (hf : Integrable f)
    (hz : (∫ x, f x) = 0) :
    Tendsto (fun R : ℝ => R * test w (rescale R f)) atTop (𝓝 0) := by
  simpa only [hz,mul_zero] using test_limit hw hf

theorem Matched.test_decay (p : TestIndex) :
    Tendsto (fun R : ℝ => R * testValue (m.scalar R) (m.vector R) p) atTop (𝓝 0) := by
  rcases p with (_|i)|⟨i,_|j⟩
  · simp only [testValue,scalar,scalarSource_total,zoom_scalar m.metric,mul_neg]
    simpa only [neg_zero] using
      (test_vanish (w := fun _ => 1) continuous_const m.energy m.energy_zero).neg
  · simp only [testValue,scalar,scalarSource_first,zoom_scalar m.metric,mul_neg]
    simpa only [neg_zero] using
      (test_vanish (smooth_component i).continuous m.energy m.energy_zero).neg
  · simp only [testValue,vector,vectorSource_total,zoom_vector m.curvature,mul_neg]
    simpa only [neg_zero] using (test_vanish (w := fun _ => 1) continuous_const
      (m.momentum i) (m.momentum_zero i)).neg
  · have h₁ := test_vanish (smooth_component i).continuous (m.momentum j) (m.momentum_zero j)
    have h₂ := test_vanish (smooth_component j).continuous (m.momentum i) (m.momentum_zero i)
    apply Tendsto.congr' _ (show Tendsto _ atTop (𝓝 (0:ℝ)) from
      by simpa only [sub_zero,zero_div] using (h₁.sub h₂).div_const 2)
    filter_upwards with R
    change (_ - _)/2 = R * rotation (vectorSource (zoom R R L) (m.curvature.zoomed R R)) i j
    rw [vectorSource_rotation _ (m.symmetric.zoomed R R),zoom_vector m.curvature,
      zoom_vector m.curvature]
    ring

theorem Matched.error_small :
    Tendsto (fun R : ℝ => R * errorSize (m.scalar R) (m.vector R)) atTop (𝓝 0) :=
  error_decay m.test_decay

end JSPPenrose.RestCorrection
