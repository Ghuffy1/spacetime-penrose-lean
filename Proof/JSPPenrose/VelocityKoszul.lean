import JSPPenrose.VelocityMetric
import JSPPenrose.ParallelCommute

/-! The Koszul formula produces a velocity for the Levi-Civita connection on each pair of fixed fields. -/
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

section
omit [T2Space X]

lemma compatibility (d : SmoothInitialData X) (U : SpatialVectorField X)
    (hv : Regular V) (hw : Regular W) :
    along U (pair d V W) x = pair d (d.covariantDerivative U V) W x +
      pair d (d.covariantDerivative U W) V x := by
  rw [along,derivative_pair hv hw,d.metric.symm x (V x)]
  rfl

lemma torsion (d : SmoothInitialData X) (hu : Regular U) (hv : Regular V)
    (W : SpatialVectorField X) :
    pair d (Lb U V) W x =
      pair d (d.covariantDerivative U V) W x - pair d (d.covariantDerivative V U) W x := by
  simp only [pair,← d.connection_torsion_free ((hu x).mdifferentiableAt (by simp))
    ((hv x).mdifferentiableAt (by simp)),map_sub,sub_apply,covariantDerivative_apply]

lemma koszul (d : SmoothInitialData X) (hu : Regular U) (hv : Regular V) (hw : Regular W) :
    (1/2:ℝ) * (((along U (pair d V W) x + along V (pair d W U) x -
      along W (pair d U V) x) + pair d (Lb U V) W x - pair d (Lb V W) U x) +
      pair d (Lb W U) V x) = pair d W (d.covariantDerivative U V) x := by
  rw [compatibility d U hv hw,compatibility d V hw hu,compatibility d W hu hv,
    torsion d hu hv W, torsion d hv hw U, torsion d hw hu V]
  rw [show pair d W (d.covariantDerivative U V) x =
    pair d (d.covariantDerivative U V) W x from d.metric.symm x _ _]
  ring

end

include H in
lemma MetricJet.covariant (hu : Regular U) (hv : Regular V) :
    ∃ C, VectorJet (fun t => (D t).covariantDerivative U V) C := by
  apply H.raise
  intro W hw x
  have h := ((((H.change _ _ hv hw).diff hu).add ((H.change _ _ hw hu).diff hv)).sub
    ((H.change _ _ hu hv).diff hw)).add (H.change _ _ (bracket hu hv) hw)
  have k := (h.sub (H.change _ _ (bracket hv hw) hu)).add (H.change _ _ (bracket hw hu) hv)
  exact (((Jet.const (1/2)).mul k).admits x).local_eq
    (Eventually.of_forall fun _ t => koszul (D t) hu hv hw)

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
