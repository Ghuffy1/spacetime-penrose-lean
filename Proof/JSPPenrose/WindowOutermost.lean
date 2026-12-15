import JSPPenrose.WindowZeroBarriers

/-! Transfer of maximality from the future zero-expansion problem. -/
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


theorem Problem.solution (h : Problem data B σ g u)
    (hf : Outermost (shifted data σ h.level) g f) : Solution data B σ g u f := by
  have hhs : body f ⊆ body g := hf.free.trans (fun _ hp => (show _ < (0:ℝ) from hp).le)
  have hc : assigned σ B ⊆ {p | f p < 0} := h.toSeparates.points.symm.subset.trans hf.encloses
  refine ⟨⟨hf.toCut,hc,h.avoids.mono_left hhs⟩,hf.free,?_,?_⟩
  · intro p hp
    exact sub_eq_zero.mp ((shifted_lev data σ h.level (hf.regular _ hp)).symm.trans (hf.marginal _ hp))
  intro E he hu
  exact hf.greatest _ ⟨he.compact,he.free.trans (h.toCut.inside data).subset,
    h.toSeparates.points.subset.trans he.contains,he.surface,hu.shift h.level⟩

theorem solvable (data : SmoothInitialData M)
    (ham : ∀ D : SmoothInitialData M, HasOutermost D) : Solvable data := by
  intro B σ g u h
  obtain ⟨f,hf⟩ := ham _ _ h.strict
  exact ⟨f,h.solution hf⟩

end SmoothWindow

variable [ConnectedSpace M]

theorem MarginalData.numerical_from_outermost (h : MarginalData data e)
    (q : ADMCharges (e.metricInCoordinates data) (e.tensorInCoordinates data))
    (ham : ∀ D : SmoothInitialData M, SmoothWindow.HasOutermost D)
    (riemannian : HalfInequality.{u}) :
    penroseAreaRadius data.minimumSmoothEnclosingArea ≤ q.mass ∧
      (0 < penroseAreaRadius data.minimumSmoothEnclosingArea → ‖q.momentum‖ < q.energy) := by
  let : SigmaCompactSpace M := e.sigmaCompactSpace
  exact h.numerical_from_prescribed q (fun D _ _ => SmoothWindow.solvable D ham) riemannian

end JSPPenrose.FixedProfileJet.ExhaustionData
