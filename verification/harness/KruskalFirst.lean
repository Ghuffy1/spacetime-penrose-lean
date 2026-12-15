import JSPPenrose.KruskalSmooth
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# A first-order formulation of Schwarzschild rigidity

Differentiate the global normal. The three directional derivatives of the
ambient metric are the Koszul terms in the covariant derivative of the normal.
The equalities are imposed directly on every tangent pair on the given manifold.
-/

noncomputable section
namespace PenroseSpec.Kruskal
open Manifold Set Filter
open scoped ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "K" => (ℝ × ℝ) × V
local notation "I₃" => 𝓡∂ 3
local notation "D" => mvfderiv (I := 𝓡∂ 3)

universe u
variable {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold I₃ ∞ X]

def dg (m : ℝ) (y u v w : K) :=
  deriv (fun t : ℝ => metric m (y+t • u) v w) 0

def secondForm (m : ℝ) (A N : X → K) (p : X) (v w : T p) : ℝ :=
  let y := A p
  let u := D A p v
  let z := D A p w
  metric m y (D N p v) z +
    (dg m y u (N p) z + dg m y (N p) u z - dg m y z u (N p)) / 2

def direct (d : Data X) (m : ℝ) : Prop :=
  0 < m ∧ ∃ (A N : X → K),
    IsProperMap A ∧ Topology.IsClosedEmbedding A ∧
    ContMDiff I₃ 𝓘(ℝ,K) ∞ A ∧ (∀ p, Function.Injective (D A p)) ∧
    ContMDiff I₃ 𝓘(ℝ,K) ∞ N ∧
    (∀ p ∈ (I₃).interior X, (A p).1.1 < 0 ∧ 0 < (A p).1.2) ∧
    (∀ p ∈ (I₃).boundary X, (A p).1.1 ≤ 0 ∧ 0 ≤ (A p).1.2 ∧ value (A p) = 0) ∧
    ∀ p : X,
      -1 < value (A p) ∧ ‖(A p).2‖ = 1 ∧
      0 < (N p).1.1 ∧ 0 < (N p).1.2 ∧ ⟪(A p).2,(N p).2⟫ = 0 ∧
      metric m (A p) (N p) (N p) = -1 ∧
      (∀ v : T p, ⟪(A p).2,(D A p v).2⟫ = 0 ∧ metric m (A p) (N p) (D A p v) = 0) ∧
      ∀ v w : T p, d.g.inner p v w = metric m (A p) (D A p v) (D A p w) ∧
        d.k p v w = secondForm m A N p v w

def firstOrder : Prop :=
  ∀ (M : Type u) [_a : TopologicalSpace M] [_b : T2Space M] [_c : ConnectedSpace M]
    [_f : ChartedSpace (EuclideanHalfSpace 3) M] [_g : IsManifold I₃ ∞ M]
    (data : Data M) (chart : EndChart M), assumptions data chart →
    (∃ E P, fluxes data chart E P) ∧ ∀ E P, fluxes data chart E P →
    ‖P‖ ≤ E ∧ Real.sqrt (areaMin data / (16 * Real.pi)) ≤ mass E P ∧
    (mass E P = Real.sqrt (areaMin data / (16 * Real.pi)) →
      (mass E P = 0 ∧ flatSlice data) ∨ direct data (mass E P))

end PenroseSpec.Kruskal
