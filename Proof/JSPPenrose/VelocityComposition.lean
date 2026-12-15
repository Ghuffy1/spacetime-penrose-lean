import JSPPenrose.VelocityDivergence

/-! A product rule for pointwise endomorphisms acting on varying fields. -/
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

variable {N₁ : ℝ → Operator X} {s₁ : SpatialVectorField X → SpatialVectorField X}

omit [T2Space X] in
lemma movement (hy : P.Flat y) (L : Operator X)
    (V : SpatialVectorField X) (p : Form X) :
    ∑ i, column P V y i * p y (applyField L (P.field i) y) = p y (applyField L V y) :=
  fixed_lift P hy V ((p y).comp (L y))

lemma OperatorJet.moving (h : OperatorJet M₁ r) (k : VectorJet Y V) :
    VectorJet (fun t => applyField (M₁ t) (Y t)) (applyField (M₁ 0) V + r (Y 0)) := by
  intro f hf x n
  obtain ⟨P⟩ := Local.window x
  have h0 := k.slices 0
  have hc (i) := Jet.fixed ((k.column P i).slices 0)
  have he := (Jet.sum Finset.univ fun i =>
    ((k.column P i).sub (hc i)).mul (h _ (P.field_reg i) _ hf)).add (h _ h0 _ hf)
  apply (he x n).local_eq
  · filter_upwards [P.near] with y hy t
    simp only [along,sub_mul,Finset.sum_sub_distrib]
    rw [movement hy (M₁ t) (Y t) (δ f),movement hy (M₁ t) (Y 0) (δ f),sub_add_cancel]
  filter_upwards [P.near] with y hy
  simp only [along,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,sub_self,zero_mul,
    sub_zero,add_zero,map_add]
  rw [movement hy (M₁ 0) V (δ f)]

lemma OperatorJet.comp (h : OperatorJet M₁ r) (k : OperatorJet N₁ s₁) :
    OperatorJet (fun t y => (M₁ t y).comp (N₁ t y))
      (fun V => applyField (M₁ 0) (s₁ V) + r (applyField (N₁ 0) V)) :=
  fun _ hv => h.moving (k _ hv)

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
