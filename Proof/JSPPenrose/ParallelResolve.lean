import JSPPenrose.ParallelBasis

/-! Replacing the second slot of a pairing by projection onto a frame leaves its value and first derivative unchanged at the center. -/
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

namespace Parallel
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 110000
open ContinuousLinearMap
variable {ι : Type*} [Fintype ι] {u v : SpatialTangent x} {U Z : SpatialVectorField X}

variable {B : ι → SpatialVectorField X}

variable (H : Frame d x B)

variable (d B) in
def project (V : SpatialVectorField X) : SpatialVectorField X :=
  ∑ i, pair d (B i) V • B i

include H

omit [T2Space X] in
lemma project_reg (h : Regular V) : Regular (project d B V) := by
  apply regular_sum
  intro i y
  exact (pair_reg d (H.flat i).reg h y).smul_section ((H.flat i).reg y)

omit [T2Space X] in
lemma recover (V : SpatialVectorField X) : project d B V x = V x := by
  rw [project,Finset.sum_apply]
  exact H.resolve _

omit [T2Space X] in
lemma recover_jet (h : Regular V) (u : SpatialTangent x) :
    d.connection (project d B V) x u = d.connection V x u := by
  have ha (i : ι) : Regular (pair d (B i) V • B i) := fun y =>
    (pair_reg d (H.flat i).reg h y).smul_section ((H.flat i).reg y)
  rw [project,connection_sum d _ ha]
  apply Eq.trans _ (H.resolve _)
  apply Finset.sum_congr rfl
  intro i _
  rw [product d (pair_reg _ (H.flat i).reg h) (H.flat i).reg,
    derivative_pair (H.flat i).reg h,(H.flat i).jet,zero_apply,map_zero,zero_apply,
    zero_add,smul_zero,zero_add]

omit [T2Space X] in
lemma recover_pair (h : Regular V) (k : Regular W) (u : SpatialTangent x) :
    δ (pair d V (project d B W)) x u = δ (pair d V W) x u := by
  rw [derivative_pair h (project_reg H k),recover_jet H k,recover H,derivative_pair h k]

end Parallel
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
