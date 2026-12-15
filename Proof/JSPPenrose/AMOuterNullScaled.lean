import JSPPenrose.AMOuterNullAction

/-! The scaled corrected flux is the image of the bilinear response by the inverse metric. -/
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
local notation "C" => e.toSmoothCoordinateChart

def rescaled (e : AsymptoticEnd X) (R : Potentials d) (ℓ : Λ) (x : X) : E :=
  let c := e.toSmoothCoordinateChart
  let y := e.chart x
  let G := form c d y
  let B := SmoothFlow.dual c d R.Y y
  (R.N x + 1)⁻¹ • G.inverse
    (response (R.u x) B (firstWeight y • electricForm c R y)
      (firstWeight y • twistForm c R y)
      (G.inverse (rootRadius y • (B - ℓ) - (rootRadius y * R.N x) • ℓ)) (rootRadius y * R.N x))

lemma rescaled_eq (H : Equations R) (hx : x ∈ e.chart.source) {v : SpatialTangent x}
    (hv : fixedDual e d ℓ v) :
    rescaled e R ℓ x = ‖e.chart x‖^2 • push C x (weighted R x - q R x v) := by
  have hs : firstWeight (e.chart x) * rootRadius (e.chart x) = ‖e.chart x‖^2 := by
    rw [firstWeight,mul_assoc,rootRadius,Real.mul_self_sqrt (norm_nonneg _),sq]
  have hg (v) : (form C d (e.chart x)).inverse (form C d (e.chart x) v) = v :=
    (form_inverse C d (e.chart.map_source hx)).inverse_apply_eq.mpr rfl
  let B := SmoothFlow.dual C d R.Y (e.chart x)
  have hz :
      rootRadius (e.chart x) • (B - ℓ) - (rootRadius (e.chart x) * R.N x) • ℓ =
      rootRadius (e.chart x) • (B - ℓ - R.N x • ℓ) := by
    rw [smul_sub _ (B - ℓ),smul_smul]
  have hr := response_push C H hx (R.Y x - (R.N x + 1) • v)
  rw [show e.toSmoothCoordinateChart.chart x = e.chart x from rfl] at hr
  unfold rescaled
  dsimp only
  rw [hz,map_smul,lift_residual hx R hv,response_scale,hs,hr,map_smul,hg,
    ← scaled_difference H v]
  unfold push
  rw [map_smul,smul_comm]

def SmallFlux (e : AsymptoticEnd X) (R : Potentials d) (ℓ : Λ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ x in cocompact X, ∀ v : SpatialTangent x, fixedDual e d ℓ v →
    ‖e.chart x‖ ^ 2 * ‖push e.toSmoothCoordinateChart x (weighted R x - q R x v)‖ ≤ δ

end Null

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
