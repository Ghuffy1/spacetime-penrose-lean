import JSPPenrose.AMOuterNullChart

/-! A bilinear expression for the residual after subtracting a gradient gauge. -/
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

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 105000



local notation "ι₃" => (𝓡∂ 3)
local notation "ι₁" => 𝓘(ℝ,ℝ)
local notation "∂₃" => mvfderiv (I:=𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
variable {e : AsymptoticEnd X} {L : ℝ} {y : E} {p : X}
    {ℓ : Λ} {u : ℝ} {v : E}

namespace Null

open scoped Develop.Instances
variable (c : SmoothCoordinateChart X)

def response (u : ℝ) (B F : Λ) (D : Develop.Form E) (Z : E) (n : ℝ) : Λ :=
  F Z • B - B Z • F - (u/2) • D Z + n • F

lemma response_scale (a b u : ℝ) (B F : Λ) (D : Develop.Form E) (Z : E) (n : ℝ) :
    response u B (a • F) (a • D) (b • Z) (b*n) = (a*b) • response u B F D Z n := by
  ext w
  simp only [response,sub_apply,smul_apply,smul_eq_mul,add_apply,map_smul]
  ring

lemma response_push (H : Equations R) (hx : x ∈ c.chart.source) (v : SpatialTangent x) :
    response (R.u x) (SmoothFlow.dual c d R.Y (c.chart x)) (electricForm c R (c.chart x))
      (twistForm c R (c.chart x)) (push c x v) (R.N x) =
    form c d (c.chart x) (push c x (q R x v + R.N x • electric R x)) := by
  ext w
  obtain ⟨t,ht⟩ := (c.chartDifferential_isInvertible hx).surjective w
  rw [← show push c x t = w from ht]
  simp only [response,add_apply,sub_apply,smul_apply,smul_eq_mul,
    electric_push c R hx,lower_push c R hx,rotation_push c H hx,push_metric c d hx]
  simp only [q,map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul]
  ring

lemma lift_residual (hx : x ∈ e.chart.source) (R : Potentials d) {v : SpatialTangent x}
    (hv : fixedDual e d ℓ v) :
    (form e.toSmoothCoordinateChart d (e.chart x)).inverse
      (SmoothFlow.dual e.toSmoothCoordinateChart d R.Y (e.chart x) - ℓ - R.N x • ℓ) =
      push e.toSmoothCoordinateChart x (R.Y x - (R.N x + 1) • v) := by
  let c := e.toSmoothCoordinateChart
  apply (form_inverse c d (c.chart.map_source hx)).inverse_apply_eq.mpr
  ext w
  obtain ⟨t,ht⟩ := (c.chartDifferential_isInvertible hx).surjective w
  rw [← show push c x t = w from ht]
  symm
  change form c d (c.chart x) (push c x (R.Y x - (R.N x + 1) • v)) (push c x t) =
    (SmoothFlow.dual c d R.Y (c.chart x) - ℓ - R.N x • ℓ) (push c x t)
  rw [push_metric c d hx,map_sub (d.metric.inner x),sub_apply,map_smul (d.metric.inner x),
    smul_apply,smul_eq_mul,hv,sub_apply,sub_apply,lower_push c R hx,smul_apply,smul_eq_mul]
  unfold c
  ring

lemma scaled_difference (H : Equations R) (v : SpatialTangent x) :
    (R.N x + 1)⁻¹ • (q R x (R.Y x - (R.N x + 1) • v) + R.N x • electric R x) =
      weighted R x - q R x v := by
  have hq : q R x (R.Y x - (R.N x + 1) • v) =
      current R x - (R.N x + 1) • q R x v := by
    rw [current,flux_value]
    simp only [q,map_sub,map_smul,smul_eq_mul,sub_smul,mul_smul,smul_sub]
    rw [smul_comm (R.u x) (R.N x + 1)]
    abel
  rw [hq,sub_add_eq_add_sub,smul_sub,inv_smul_smul₀ (pos H x).ne']
  rfl

end Null

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
