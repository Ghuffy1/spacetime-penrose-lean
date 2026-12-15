import JSPPenrose.ConformalJetFixed

/-! The strict potential gives a globally positive conformal family with strict dominant energy for every positive parameter. -/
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

namespace Feasible
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 110000
local notation "E" => SpatialPoint
local notation "𝓕" => Filter.cocompact E
open BoundaryPoint

namespace Potential
variable (A : Potential e d)


open Velocity Velocity.Directions RestCorrection
variable {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}
  {β : Boost} {σ : ConnectedComponents (BoundaryPoint X) → HorizonSign} {t : ℝ}

def family (A : Potential e d) := Conformal.path (fun _ => d) A.reg

lemma bounded_field [ConnectedSpace X] (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty) :
    Bdd A.φ := by
  obtain ⟨K,_,hK⟩ := e.exists_upperBound_of_directionDecay d hd hc A.φ A.reg one_pos A.decay
  exact ⟨K,fun y => by rw [abs_of_pos (A.positive y)]; exact hK y⟩

omit [T2Space X] in
lemma nonnegative (y : X) : 0 ≤ A.φ y := (A.positive y).le

omit [T2Space X] in
lemma family_eq (ht : 0 ≤ t) :
    A.family t = d.conformalPerturbation A.φ A.reg A.nonnegative t ht := by
  have hp : Conformal.parameter A.φ t = t :=
    ite_eq_left (fun y => add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht (A.nonnegative y)))
  have he : Conformal.factor A.φ t = fun y => 1 + t * A.φ y := by
    funext y
    rw [Conformal.factor,hp]
  simp only [family,Conformal.path,he,conformalPerturbation]

omit [T2Space X] in
lemma strict (hdec : d.SatisfiesDominantEnergyCondition) (ht : 0 < t) :
    ∀ x : X, StrictAt (A.family t) x := by
  rw [A.family_eq ht.le]
  exact d.conformalPerturbation_strictDominantEnergy_of_regularized_equation
    A.φ A.drift A.regularizer A.forcing A.reg A.nonnegative A.drift_dominates A.forcing_pos
      A.equation hdec t ht

end Potential
end Feasible
end Robinson.Moments
end JSPPenrose.FixedProfileJet.ExhaustionData
