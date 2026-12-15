import JSPPenrose.DustApprox
import JSPPenrose.MomentFrame

/-! Differentiating finite families of scalar functions and smooth sections of the tangent bundle. -/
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

omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] in
lemma scalar_sum (f : ι → X → ℝ) (h : ∀ i, C∞ (f i)) (v : SpatialTangent x) :
    δ (fun y => ∑ i, f i y) x v = ∑ i, δ (f i) x v := by
  have he : (fun y => ∑ i, f i y) = ∑ i, f i := by funext y; simp
  rw [he]
  have hsum (s : Finset ι) : δ (∑ i ∈ s, f i) x = ∑ i ∈ s, δ (f i) x := by
    classical
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        change δ (fun _ : X => (0:ℝ)) x = 0
        rw [mvfderiv_const]
    | @insert i s hi ih =>
      have hm : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (∑ k ∈ s, f k) x := MDifferentiableAt.sum
        (fun k (_ : k ∈ s) => (h k x).mdifferentiableAt (by simp))
      rw [Finset.sum_insert hi, Finset.sum_insert hi, mvfderiv_add
        ((h i _).mdifferentiableAt (by simp)) hm,ih]
  rw [hsum,_root_.sum_apply]

omit [T2Space X] in
lemma regular_sum (B : ι → SpatialVectorField X) (h : ∀ i, Regular (B i)) :
    Regular (∑ i, B i) := by
  have he : (∑ i, B i) = fun y => ∑ i, B i y := by funext y; simp
  rw [he]
  exact fun x => ContMDiffAt.sum_section fun i _ => h i x

omit [T2Space X] in
lemma connection_sum (d : SmoothInitialData X) (B : ι → SpatialVectorField X)
    (h : ∀ i, Regular (B i)) (v : SpatialTangent x) :
    d.connection (∑ i, B i) x v = ∑ i, d.connection (B i) x v := by
  rw [d.connection_sum Finset.univ B x (fun i _ => (h i x).mdifferentiableAt (by simp))]
  exact _root_.sum_apply _ _ v

omit [T2Space X] in
lemma product (d : SmoothInitialData X) (hf : C∞ f) (h : Regular V)
    (v : SpatialTangent x) :
    d.connection (f • V) x v = f x • d.connection V x v + δ f x v • V x := by
  rw [d.connection.isCovariantDerivativeOnUniv.leibniz ((h x).mdifferentiableAt (by simp))
    ((hf x).mdifferentiableAt (by simp))]
  rfl

end Parallel
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
