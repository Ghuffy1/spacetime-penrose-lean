import JSPPenrose.SmoothWindowUpper
import JSPPenrose.SmoothWindowLower
import JSPPenrose.SmoothWindowForcing

/-! The smooth prescribed-expansion problem with strict inner and outer inequalities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


universe u
open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M} {f : M → ℝ} {p : M}
    {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {H A K V W U : Set M} {σ : HorizonSign} {k a b μ χ η ε Δ cap C κ : ℝ}

open NormalCollarData EmbeddedSurface EmbeddedSurface.UnitNormalField

variable [T2Space M]

open TopologicalSpace

variable {D E Z T G : Set M} {s t : ℝ}


open Function SmoothInitialData
namespace SmoothWindow
variable {c : SmoothCoordinateChart M} {g : M → ℝ}

variable {u v j : M → ℝ}

variable [SigmaCompactSpace M]


theorem Cut.upper (h : Cut f) (hs : ∀ p, f p = 0 → lev data σ f p ≤ u p) :
    Upper data σ u (body f) := by
  intro p hp
  have hz : f p = 0 := (h.front data).1.subset hp
  exact ⟨f,h.smooth _,h.regular _ hz,hz,Eventually.of_forall fun _ => Iff.rfl,hs _ hz⟩

def StrictInner (data : SmoothInitialData M) (B : ConnectedComponents (BoundaryPoint M) → HorizonSign)
    (σ : HorizonSign) (u : M → ℝ) : Prop :=
  ∀ z : BoundaryPoint M, B (ConnectedComponents.mk z) = σ →
    data.boundaryUnitNormal.nullExpansion σ z < u z

structure Problem (data : SmoothInitialData M)
    (B : ConnectedComponents (BoundaryPoint M) → HorizonSign)
    (σ : HorizonSign) (g u : M → ℝ) : Prop extends Separates B σ g where
  level : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u
  inner : StrictInner data B σ u
  outer : ∀ p, g p = 0 → u p < lev data σ g p

structure Solution (data : SmoothInitialData M)
    (B : ConnectedComponents (BoundaryPoint M) → HorizonSign)
    (σ : HorizonSign) (g u f : M → ℝ) : Prop extends Separates B σ f where
  inside : body f ⊆ {p | g p < 0}
  equation : ∀ p, f p = 0 → lev data σ f p = u p
  greatest : ∀ E, SmoothRegionFor B σ (body g) E → Upper data σ u E → E ⊆ body f

def Solvable (data : SmoothInitialData M) : Prop :=
  ∀ B σ g u, Problem data B σ g u → ∃ f, Solution data B σ g u f

omit [T2Space M] [SigmaCompactSpace M] in
theorem strict_inner (h : SearchParameters data B f K a μ) (hk : -a < k)
    (σ : HorizonSign) : StrictInner data B σ (fun _ => k) := by
  intro z hz
  rw [h.height.expansion z]
  exact (h.interval σ z ⟨z,hz,rfl⟩).trans hk

end SmoothWindow

end JSPPenrose.FixedProfileJet.ExhaustionData
