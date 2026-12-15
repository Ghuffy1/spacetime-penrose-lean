import JSPPenrose.SmoothWindowLaws

/-! Numerical reduction to a smooth prescribed-expansion problem and Riemannian comparison. -/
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


variable [ConnectedSpace M]

def PrescribedSearches (e : AsymptoticEnd M) : Prop :=
  ∀ (D : SmoothInitialData M) (E : ℝ), RestExterior D e E → SmoothWindow.Solvable D

theorem PrescribedSearches.barriers (h : PrescribedSearches e) : RestBarriers e := by
  intro D E he R _ B f a μ hp σ k H hk hn _ hi
  let : SigmaCompactSpace M := e.sigmaCompactSpace
  let : NoncompactSpace M := e.noncompactSpace_of_decay D he.decay
  exact (h D E he).laws (hi _ hk.le hn) (SmoothWindow.strict_inner hp hk σ)

theorem MarginalData.numerical_from_prescribed (h : MarginalData data e)
    (q : ADMCharges (e.metricInCoordinates data) (e.tensorInCoordinates data))
    (prescribed : PrescribedSearches e) (riemannian : HalfInequality.{u}) :
    penroseAreaRadius data.minimumSmoothEnclosingArea ≤ q.mass ∧
      (0 < penroseAreaRadius data.minimumSmoothEnclosingArea → ‖q.momentum‖ < q.energy) :=
  h.numerical_from_barriers q prescribed.barriers riemannian

end JSPPenrose.FixedProfileJet.ExhaustionData
