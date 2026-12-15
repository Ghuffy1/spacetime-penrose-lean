import JSPPenrose.PotentialFamily

/-! The ADM charges, timelike inequality and integrability along the strict path. -/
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

def price (A : Potential e d) (β : Boost) := β.γ * (-A.flux / (2 * Real.pi))

omit [T2Space X] in
lemma charges (hd : e.HasRequiredDecay d)
    (q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)) (ht : 0 ≤ t) :
    ∃ q' : ADMCharges (e.metricInCoordinates (A.family t)) (e.tensorInCoordinates (A.family t)),
      q'.energy = q.energy - t * A.flux / (2 * Real.pi) ∧ q'.momentum = q.momentum := by
  rw [A.family_eq ht]
  exact e.exists_conformalPerturbation_admCharges d A.φ A.reg A.nonnegative t ht hd 1
    (by norm_num) A.decay q A.flux A.radial_flux

variable [ConnectedSpace X]

theorem admissible (hc : d.IsComplete) (hd : e.HasRequiredDecay d)
    (hcore : e.compactSet.Nonempty) (hi : d.HasIntegrableConstraints)
    (hdec : d.SatisfiesDominantEnergyCondition) (hq : ‖q.momentum‖ < q.energy)
    (β : Boost) (ht : 0 ≤ t) :
    (A.family t).IsComplete ∧ e.HasRequiredDecay (A.family t) ∧
    (A.family t).HasIntegrableConstraints ∧
    ∃ q' : ADMCharges (e.metricInCoordinates (A.family t)) (e.tensorInCoordinates (A.family t)),
      ‖q'.momentum‖ < q'.energy ∧ supportEnergy β q' = supportEnergy β q + t * A.price β := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [A.family_eq ht]
    exact d.isComplete_conformalPerturbation A.φ A.reg A.nonnegative t ht hc
  · rw [A.family_eq ht]
    exact e.hasRequiredDecay_conformalPerturbation d A.φ A.reg A.nonnegative t ht hd 1
      (by norm_num) A.decay
  · rw [A.family_eq ht]
    exact A.toScalarEquationCoefficients.conformalPerturbation_hasIntegrableConstraints
      hd hcore hi hdec A.φ A.reg A.nonnegative A.decay A.equation t ht
  obtain ⟨q',he,hp⟩ := A.charges hd q ht
  refine ⟨q',?_,?_⟩
  · rw [he,hp]
    exact hq.trans_le (le_sub_iff_add_le.mpr <| add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos ht A.negative.le) (by positivity)))
  rw [supportEnergy,supportEnergy,he,hp,price]
  ring

end Potential
end Feasible
end Robinson.Moments
end JSPPenrose.FixedProfileJet.ExhaustionData
