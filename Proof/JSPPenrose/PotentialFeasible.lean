import JSPPenrose.PotentialAdmissible

/-! The strict potential is a feasible perturbation with a nondecreasing enclosing area. -/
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

variable [ConnectedSpace X]
  (hc : d.IsComplete) (hd : e.HasRequiredDecay d) (hcore : e.compactSet.Nonempty)
  (hi : d.HasIntegrableConstraints) (hdec : d.SatisfiesDominantEnergyCondition)
  (hq : ‖q.momentum‖ < q.energy) (β : Boost)
  (hz : ∀ p : BoundaryPoint X,
    d.boundaryUnitNormal.nullExpansion (σ (ConnectedComponents.mk p)) p = 0)

include hd hcore hz in
theorem face : FaceChange A.family id σ (fun _ => 4) := by
  have h := Face.transform (d:=d) A.reg (A.bounded_field hd hcore) (Conformal.marginal d σ hz)
    (Face.source_fixed A.reg (A.bounded_field hd hcore) fun p t => rfl)
  rw [show A.family = Conformal.path (fun _ => d) A.reg from rfl]
  convert h using 1
  funext p
  rw [Pi.sub_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,
    show Face.slopeAt d A.φ p = -1 from A.normal p]
  ring

include hd hcore in
lemma envelope {I : Type*} [Nonempty I] :
    Envelope (fun s => (A.family s).minimumSmoothEnclosingArea) (0 : I → ℝ) := by
  obtain ⟨K, hk,hK⟩ := e.exists_upperBound_of_directionDecay d hd hcore A.φ A.reg one_pos A.decay
  intro a ha
  obtain ⟨i⟩ := ‹Nonempty I›
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have h0 : A.family 0 = d := Conformal.initial (D:=fun _ => d) rfl A.reg
  rw [h0,A.family_eq ht'.le]
  apply le_trans _ (d.conformalPerturbation_minimumArea_bounds A.φ A.reg
    A.nonnegative K hk.le hK t ht'.le).1
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht'.le (ha i).le)

include hc hd hcore hi hdec hq hz in
theorem path {I : Type*} [Nonempty I] :
    Feasible.Path q β A.forcing id σ A.family A.response (fun _ => 4) (0 : I → ℝ) (A.price β) := by
  refine ⟨Conformal.constraint A.reg (A.bounded_field hd hcore) (Conformal.forced A)
    A.forcing_pos hdec,?_,A.face hd hcore hz,A.envelope hd hcore,?_⟩
  · intro _
    refine ⟨∅,isCompact_empty,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht x _
    exact A.strict hdec (show 0 < t from ht) x
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact A.admissible hc hd hcore hi hdec hq β (show 0 < t from ht).le

end Potential
end Feasible
end Robinson.Moments
end JSPPenrose.FixedProfileJet.ExhaustionData
