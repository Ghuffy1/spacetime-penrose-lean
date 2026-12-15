import JSPPenrose.VelocityIdentify
import JSPPenrose.VelocityGammaDiv

/-! The trace velocity can be computed in any fixed frame after proving its local existence. -/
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

def OperatorJet (M₁ : ℝ → Operator X) (r : SpatialVectorField X → SpatialVectorField X) :=
  ∀ V, Regular V → VectorJet (fun t => applyField (M₁ t) V) (r V)

namespace OperatorJet

lemma trace_exists (h : OperatorJet M₁ r) (d : SmoothInitialData X) :
    ∃ f, Jet (fun t y => tr (M₁ t y)) f := by
  apply glue
  intro x
  obtain ⟨P⟩ := Local.window x
  have hj := Jet.sum Finset.univ fun i =>
    (h _ (P.field_reg i)).reverse d (P.dual_reg d i)
  apply (hj.admits x).local_eq
  filter_upwards [P.near] with y hy t using (trace_window (d:=d) hy (M₁ t y)).symm

lemma trace_rate (E : Frame d x B) (h : OperatorJet M₁ r)
    (hf : Jet (fun t y => tr (M₁ t y)) f) :
    f x = ∑ i, 𝑔 x (r (B i) x) (B i x) := by
  have hj := Jet.sum Finset.univ fun i =>
    (h _ (E.flat i).reg).reverse d (E.flat i).reg
  exact hf.identify hj fun t => trace_dual d _ _ E.resolve (M₁ t x)

lemma trace (h : OperatorJet M₁ r) (d : SmoothInitialData X)
    (hf : ∀ {ι : Type} [Fintype ι] (x : X) (B : ι → SpatialVectorField X),
      Frame d x B → ∑ i, d.metric.inner x (r (B i) x) (B i x) = f x) :
    Jet (fun t y => tr (M₁ t y)) f := by
  obtain ⟨a,ha⟩ := h.trace_exists d
  apply ha.congr rfl
  funext x
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  obtain ⟨B,E,_⟩ := Parallel.frame d x (stdOrthonormalBasis ℝ (SpatialTangent x))
  exact (h.trace_rate E ha).trans (hf x B E)

end OperatorJet

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
