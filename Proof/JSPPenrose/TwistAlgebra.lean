import JSPPenrose.TwistDual

/-! Compute the twist flux as a continuous expression in the metric and the normalized shift and its exterior derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

open scoped Develop.Instances
open Develop

variable (c : SmoothCoordinateChart X) {y : SpatialPoint}

local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint

def action (u n : ℝ) (B : Λ) (Y : E) (D : Develop.Form E) (Z : E) : Λ :=
  (n / (2*u)) • ((-(u^2)) • (D Z) + B Z • D Y - D Y Z • B)

lemma action_scale (a b u n : ℝ) (B : Λ) (Y : E) (D : Develop.Form E) (Z : E) :
    action u n B Y (a • D) (b • Z) = (a*b) • action u n B Y D Z := by
  ext w
  simp only [action,smul_apply,smul_eq_mul,map_smul,add_apply,sub_apply]
  ring

lemma shift_at (hx : x ∈ c.chart.source) :
    shiftForm c R (c.chart x) = (R.N x)⁻¹ • form c d (c.chart x) (push c x (R.Y x)) := by
  rw [shiftForm,SmoothFlow.dual,SmoothCoordinateChart.vectorInCoordinates,c.chart.left_inv hx]
  rfl

def angularForm (c : SmoothCoordinateChart X) (R : Potentials d) (x : X) :=
  alt (fderiv ℝ (shiftForm c R) (c.chart x))

lemma flux_action (H : Equations R) (hx : x ∈ c.chart.source)
    (hu : 0 < R.u x) (hn : 0 < R.N x) (v : SpatialTangent x) :
    form c d (c.chart x) (push c x (q R x v)) =
      action (R.u x) (R.N x) (form c d (c.chart x) (push c x (R.Y x)))
        (push c x (R.Y x)) (angularForm c R x) (push c x v) := by
  ext w
  obtain ⟨u,hu'⟩ := (c.chartDifferential_isInvertible hx).surjective w
  rw [← show push c x u = w from hu']
  simp only [action,smul_apply,smul_eq_mul,add_apply,sub_apply,push_metric c d hx]
  have h := H.curl_flux hu v u
  rw [curl_push c hx hn,curl_push c hx hn,curl_push c hx hn] at h
  unfold angularForm
  apply mul_left_cancel₀ (show 2 * R.u x * R.N x ≠ 0 by positivity)
  rw [h]
  field_simp

lemma shift_lift (hx : x ∈ c.chart.source) (hn : 0 < R.N x) :
    (form c d (c.chart x)).inverse (R.N x • shiftForm c R (c.chart x)) = push c x (R.Y x) := by
  rw [shift_at c hx,smul_inv_smul₀ hn.ne']
  exact (form_inverse c d (c.chart.map_source hx)).inverse_apply_eq.mpr rfl

lemma corrected_lift (hx : x ∈ c.chart.source) {ℓ : Λ} {v : SpatialTangent x}
    (hv : ∀ w, d.metric.inner x v w = ℓ (push c x w)) :
    (form c d (c.chart x)).inverse (shiftForm c R (c.chart x) - ℓ) =
      push c x (shifted R v) := by
  apply (form_inverse c d (c.chart.map_source hx)).inverse_apply_eq.mpr
  ext w
  obtain ⟨u,hu⟩ := (c.chartDifferential_isInvertible hx).surjective w
  rw [← show push c x u = w from hu,sub_apply,shift_at c hx,smul_apply,smul_eq_mul,
    push_metric c d hx,push_metric c d hx,shifted,map_sub,sub_apply,map_smul,smul_apply,
    smul_eq_mul,hv]

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
