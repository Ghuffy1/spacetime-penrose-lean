import JSPPenrose.AMOuterRegularity
import JSPPenrose.GenericReduction

/-! Smooth simultaneous rest searches from the steep strip compactness theorem. -/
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

variable [ConnectedSpace M] {m r : ℝ} {c : ℝ≥0}

theorem AMOuter.generic_regular [SigmaCompactSpace M] [NoncompactSpace M]
    (data : SmoothInitialData M) (B : ConnectedComponents (BoundaryPoint M) → HorizonSign)
    (K : Set M) (a μ : ℝ) : GenericSearchRegularity data B K a μ := by
  intro σ k H hk hn _ hi hf
  obtain ⟨I,O,h⟩ := AMOuter.room_search hi hk hn
  obtain ⟨f,hf,he⟩ := h.cut hf
  rw [← he]
  exact hf.search_front data

theorem AMOuter.generic_searches (e : AsymptoticEnd M) : GenericRestSearches e := by
  intro D E he R _ B f a μ _
  let : SigmaCompactSpace M := e.sigmaCompactSpace
  let : NoncompactSpace M := e.noncompactSpace_of_decay D he.decay
  exact AMOuter.generic_regular D B (e.outerTail R)ᶜ a μ

/-- The numerical spacetime reduction now has only the time-symmetric
half-manifold inequality as its geometric comparison premise. -/
theorem MarginalData.numerical_from_half (h : MarginalData data e)
    (q : ADMCharges (e.metricInCoordinates data) (e.tensorInCoordinates data))
    (riemannian : HalfInequality.{u}) :
    penroseAreaRadius data.minimumSmoothEnclosingArea ≤ q.mass ∧
      (0 < penroseAreaRadius data.minimumSmoothEnclosingArea → ‖q.momentum‖ < q.energy) :=
  h.numerical_from_generic q (AMOuter.generic_searches e) riemannian

end JSPPenrose.FixedProfileJet.ExhaustionData
