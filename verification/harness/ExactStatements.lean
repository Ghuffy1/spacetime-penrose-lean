import JSPPenrose.KruskalFirst

/-!
# Scope checks in the first derivative formulation

These statements have no proof-project imports. A mathematical chart on the
complement of a compact set is always required. Here the boundary is nonempty,
so we do not add an end-count hypothesis to the connected implication.
-/

noncomputable section
namespace PenroseSpec.Kruskal
open Manifold MeasureTheory
open scoped ContDiff Manifold Topology
local notation "I₃" => 𝓡∂ 3
universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold I₃ ∞ X]
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

def hypotheses (d : Data X) (e : EndChart X) : Prop :=
  complete d ∧ decay d e ∧ Integrable (energyDensity d) (dVol d) ∧
  Integrable (momentumNorm d) (dVol d) ∧
  (∀ p, momentumNorm d p ≤ energyDensity d p) ∧ marginal d ∧ outer d false

def claim (d : Data X) (e : EndChart X) : Prop :=
  (∃ E P, fluxes d e E P) ∧ ∀ E P, fluxes d e E P →
    ‖P‖ ≤ E ∧ Real.sqrt (areaMin d / (16 * Real.pi)) ≤ mass E P ∧
    (mass E P = Real.sqrt (areaMin d / (16 * Real.pi)) →
      (mass E P = 0 ∧ flatSlice d) ∨ direct d (mass E P))

def withBoundary : Prop :=
  ∀ (M : Type u) [_a : TopologicalSpace M] [_b : T2Space M] [_c : ConnectedSpace M]
    [_f : ChartedSpace (EuclideanHalfSpace 3) M] [_g : IsManifold I₃ ∞ M]
    (d : Data M) (e : EndChart M), ((I₃).boundary M).Nonempty → hypotheses d e → claim d e

def connectedExample : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : ConnectedSpace M)
    (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : IsManifold I₃ ∞ M)
    (d : Data M) (e : EndChart M), testCase d e ∧ direct d 2

/-- The implication with connectedness left out, also allowing empty boundary. -/
def withoutConnectedness : Prop :=
  ∀ (M : Type) [_a : TopologicalSpace M] [_b : T2Space M]
    [_f : ChartedSpace (EuclideanHalfSpace 3) M] [_g : IsManifold I₃ ∞ M]
    (d : Data M) (e : EndChart M), hypotheses d e → claim d e

/-- A violation even with a nonempty horizon, one end, both outermost tests,
and time-symmetric vacuum data. -/
def obstruction : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
    (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : IsManifold I₃ ∞ M)
    (d : Data M) (e : EndChart M), ¬ ConnectedSpace M ∧ testCase d e ∧
      hypotheses d e ∧ ¬ doubleNull M ∧ ¬ direct d 2 ∧ ¬ claim d e

end PenroseSpec.Kruskal
