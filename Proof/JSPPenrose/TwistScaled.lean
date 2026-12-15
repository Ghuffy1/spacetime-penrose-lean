import JSPPenrose.TwistRates

/-! A continuous formula for the radius-squared corrected current and its zero limit. -/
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

variable [T2Space X]
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

open scoped Develop.Instances
open AsymptoticEnd
variable {e : AsymptoticEnd X} {L : ℝ} {y : SpatialPoint} {p : X}

open Develop
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint

variable {ℓ : Λ}

def rescaled (e : AsymptoticEnd X) (R : Potentials d) (ℓ : Λ) (x : X) :=
  let c := e.toSmoothCoordinateChart
  let G := form c d (c.chart x)
  G.inverse (action (R.u x) (R.N x) (R.N x • alpha e R x) (push c x (R.Y x))
    ((‖e.chart x‖ * scale e x) • angularForm c R x)
    (G.inverse (scale e x • (alpha e R x - ℓ))))

omit [T2Space X] in
lemma rescaled_eq (H : Equations R) (hx : x ∈ e.chart.source) (hu : 0 < R.u x)
    (hn : 0 < R.N x) {v : SpatialTangent x} (hv : fixedDual e d ℓ v) :
    rescaled e R ℓ x =
      (‖e.chart x‖ ^ 2) • push e.toSmoothCoordinateChart x (q R x (shifted R v)) := by
  let c := e.toSmoothCoordinateChart
  have h0 : R.N x • alpha e R x = form c d (c.chart x) (push c x (R.Y x)) := by
    rw [alpha,shift_at e.toSmoothCoordinateChart hx,smul_inv_smul₀ hn.ne']
  have h1 : (form c d (c.chart x)).inverse (alpha e R x - ℓ) = push c x (shifted R v) :=
    corrected_lift c hx hv
  have hs : ‖e.chart x‖ * scale e x * scale e x = ‖e.chart x‖ ^ 2 := by
    rw [mul_assoc,scale,Real.mul_self_sqrt (norm_nonneg _),sq]
  have hg (w) : (form c d (c.chart x)).inverse (form c d (c.chart x) w) = w :=
    (form_inverse c d (c.chart.map_source hx)).inverse_apply_eq.mpr rfl
  unfold rescaled
  dsimp only
  rw [h0,map_smul,h1,action_scale,hs,← flux_action c H hx hu hn,map_smul,hg]

lemma action_limit {α : Type*} {l : Filter α} {U N : α → ℝ} {B : α → Λ}
    {Y Z : α → E} {D : α → Develop.Form E} {u : ℝ} {b : Λ} {y : E}
    (hu : Tendsto U l (𝓝 u)) (hu' : 0 < u) (hn : Tendsto N l (𝓝 1))
    (hb : Tendsto B l (𝓝 b)) (hy : Tendsto Y l (𝓝 y)) (hd : Tendsto D l (𝓝 0))
    (hz : Tendsto Z l (𝓝 0)) :
    Tendsto (fun a => action (U a) (N a) (B a) (Y a) (D a) (Z a)) l (𝓝 0) := by
  have hc := hn.div (hu.const_mul 2) (by positivity)
  have h1 := (hu.pow 2).neg.smul (limit_apply hd hz)
  have h2 := (limit_apply hb hz).smul (limit_apply hd hy)
  have h3 := (limit_apply (limit_apply hd hy) hz).smul hb
  have ht := hc.smul ((h1.add h2).sub h3)
  simp only [map_zero,zero_apply,smul_zero,zero_smul,add_zero,sub_zero] at ht
  exact ht

namespace Rates
variable [ConnectedSpace X] (A : Rates e R ℓ)
include A

theorem vanishing : Tendsto (rescaled e R ℓ) (cocompact X) (𝓝 0) := by
  have hz := limit_apply A.toEnd.inverse A.shift
  rw [map_zero] at hz
  have ht := action_limit A.lapse (by positivity) A.norm A.lower A.vector A.curl hz
  have hh := limit_apply A.toEnd.inverse ht
  rw [map_zero] at hh
  exact hh

theorem decay_flux (H : Equations R) : FluxDecay e R ℓ := by
  intro δ hδ
  have ht := A.vanishing.norm
  rw [norm_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hδ),A.norm.eventually_const_lt zero_lt_one,
    A.positive,End.cover e] with x he hn hu hx
  intro v hv
  rw [rescaled_eq H hx hu hn hv,norm_smul,Real.norm_of_nonneg (sq_nonneg _)] at he
  exact he.le

theorem tails (H : Equations R) : SmallTails R :=
  small_tails A.decay A.core A.norm (A.decay_flux H)

end Rates
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
