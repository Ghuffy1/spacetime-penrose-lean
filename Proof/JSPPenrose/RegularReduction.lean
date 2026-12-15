import JSPPenrose.SelectedPreparation

/-! Numerical Penrose reduction from regularity of the signed searches and the Riemannian half inequality. -/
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

def RegularRestSearches (e : AsymptoticEnd M) : Prop :=
  ∀ (D : SmoothInitialData M) E, RestExterior D e E →
    ∀ R > e.radius, ∀ B f a μ, SearchParameters D B f (e.outerTail R)ᶜ a μ →
      SearchRegularity D B (e.outerTail R)ᶜ a μ

theorem RegularRestSearches.prepares (regular : RegularRestSearches e) :
    PreparesWithBudget e := by
  intro D E h
  let : SigmaCompactSpace M := e.sigmaCompactSpace
  obtain ⟨r,hr,B,f,a,μ,hP,hc⟩ := h.regular_selection
  have hs := regular D E h r hr B f a μ hP
  intro C hC
  obtain ⟨P⟩ := hc hs C hC
  exact P.preparation h hr.le

theorem MarginalData.numerical_from_regular (h : MarginalData data e)
    (q : ADMCharges (e.metricInCoordinates data) (e.tensorInCoordinates data))
    (regular : RegularRestSearches e) (riemannian : HalfInequality.{u}) :
    penroseAreaRadius data.minimumSmoothEnclosingArea ≤ q.mass ∧
      (0 < penroseAreaRadius data.minimumSmoothEnclosingArea → ‖q.momentum‖ < q.energy) :=
  h.numerical_from_budget q regular.prepares riemannian

end JSPPenrose.FixedProfileJet.ExhaustionData
