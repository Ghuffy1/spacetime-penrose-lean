import JSPPenrose.VelocityRicci

/-! The scalar-curvature first variation from the varying metric and its trace-reversed divergence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

namespace Velocity
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 110000

open Feasible Parallel ContinuousLinearMap
variable {n : ℕ} {F G : ℝ → X → ℝ} {a b c : X → ℝ}
local notation "SD" => ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

local notation "J" => SpatialIndex
local notation "𝑔" => d.metric.inner
variable {o : X} {P : Local.Window o} {D : ℝ → SmoothInitialData X} {A : Operator X}
  {Y Z : ℝ → SpatialVectorField X} {U : SpatialVectorField X}

local notation "∇" => d.covariantDerivative
local notation "Lb" => VectorField.mlieBracket (𝓡∂ 3)
variable (H : MetricJet d D A)

local notation "C" => gamma D
local notation "P₁" => dop d A

variable {ι : Type*} [Fintype ι] {B : ι → SpatialVectorField X}
  {L : Operator X} {T : SpatialVectorField X}
local notation "trA" => Dust.trace A

variable {M₁ : ℝ → Operator X} {r : SpatialVectorField X → SpatialVectorField X}

omit [T2Space X] in
lemma op_exists (h : ∀ V, Regular V →
    ∃ W, VectorJet (fun t => applyField (M₁ t) V) W) : ∃ r, OperatorJet M₁ r := by
  exact ⟨fun V => Classical.epsilon fun W => VectorJet (fun t => applyField (M₁ t) V) W,
    fun V hv => Classical.epsilon_spec (h _ hv)⟩

omit [T2Space X] in
lemma second_frame (E : Frame d x B) (h : C∞ f) :
    ∑ i, along (B i) (along (B i) f) x = d.laplacian f x := by
  have hg : Regular (d.gradient f) := fun y => d.gradient_smooth (h y)
  rw [← div_grad,divergence_frame E]
  apply Finset.sum_congr rfl
  intro i _
  have he : along (B i) f = pair d (d.gradient f) (B i) :=
    funext fun y => (d.gradient_pairing _ _ _).symm
  rw [he,along_flat hg (E.flat i)]

namespace MetricJet
include H

lemma ricci_slot (h : OperatorJet (fun t => ricOp (D t)) r) (hv : Flat d x V) :
    𝑔 x (r V x) (V x) =
      (d.vectorDivergence (C V V) x - along V (along V trA) x) -
      2 * 𝑔 x (A x (ricOp d x (V x))) (V x) := by
  obtain ⟨a,ha,he⟩ := H.ricci hv.reg hv.reg
  have hk := H.raised hv.reg (h _ hv.reg)
  have hd := hk.identify ha (x:=x) (fun t => ric_inner _ _)
  dsimp only [applyField] at hd
  rw [he x hv hv,H.zero] at hd
  exact eq_sub_of_add_eq hd

lemma scalar (ht : Diverges d A T) (hr : Regular T) :
    Jet (fun t => (D t).scalarCurvature) (fun y =>
      2 * d.vectorDivergence T y - 2 * tr ((ricOp d y).comp (A y))) := by
  obtain ⟨r,h⟩ := op_exists (M₁ := fun t => ricOp (D t)) fun _ hv => H.ricci_raise hv
  apply h.trace d
  intro ι _ y B E
  simp only [fun i => H.ricci_slot h (E.flat i),Finset.sum_sub_distrib,← Finset.mul_sum,
    H.contracted_divergence E ht hr,second_frame E (trace_reg d H.smooth)]
  rw [commute_trace,trace_dual d _ _ E.resolve,add_sub_cancel_right]
  rfl

end MetricJet

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
