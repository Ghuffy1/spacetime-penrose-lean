import JSPPenrose.VariationIntegrability
import JSPPenrose.NormalizeCharged

/-! Smooth active tests for the momentum directions that change the ADM charge. -/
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

variable {φ ψ : Slots d → ℝ} {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}


open ContinuousLinearMap
variable (A : Dyads X)

def dyadTime (d : SmoothInitialData X) (A : Dyads X) (x : X) :=
  ∑ i, -2 * d.secondFundamentalForm x (A.left i x) (A.right i x)

def dyadSpace (d : SmoothInitialData X) (A : Dyads X) (x : X) :=
  ∑ i, (contracted d (A.left i) (A.right i) x + contracted d (A.right i) (A.left i) x)

def dyadSample (d : SmoothInitialData X) (w : X → ℝ) (A : Dyads X) :=
  sample d w (dyadTime d A) (dyadSpace d A)

omit [T2Space X] in
lemma dyad_time (d : SmoothInitialData X) : C∞ (dyadTime d A) :=
  fun x => ContMDiffAt.sum (t := Finset.univ) fun i _ =>
    contMDiffAt_const.mul (reg_tensor d (A.smooth₁ i) (A.smooth₂ i) x)

lemma dyad_space (d : SmoothInitialData X) : smoothCovector (dyadSpace d A) := by
  intro V hv
  simp only [dyadSpace,sum_apply,add_apply]
  exact fun x => ContMDiffAt.sum (t := Finset.univ) fun i _ =>
    (regular_contracted d (A.smooth₁ i) (A.smooth₂ i) _ hv x).add
      (regular_contracted d (A.smooth₂ i) (A.smooth₁ i) _ hv x)

omit [T2Space X] in
lemma dyad_pair (R : Potentials d) :
    pairing R (dyadTime d A) (dyadSpace d A) = A.pairing R := by
  funext x
  simp only [pairing,dyadTime,dyadSpace,sum_apply,add_apply,Finset.mul_sum,
    ← Finset.sum_add_distrib,Dyads.pairing]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [contracted,add_apply,smul_apply,smul_eq_mul,atomPair,productDiv]
  ring

omit [T2Space X] in
lemma conf_pair (R : Potentials d) (f : X → ℝ) :
    pairing R (confTime d f) (confSpace d f) = conformalPair R f := by
  funext x
  rw [pairing,confTime,confSpace,conformalPair,d.tensor_symmetric x (d.gradient f x),mul_neg]

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
