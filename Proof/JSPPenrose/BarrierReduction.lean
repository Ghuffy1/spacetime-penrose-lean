import JSPPenrose.SmoothSandwich

/-! Passage from smooth barriers and local separation to the signed numerical inequality. -/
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

def RestBarriers (e : AsymptoticEnd M) : Prop :=
  ∀ (D : SmoothInitialData M) E, RestExterior D e E →
    ∀ R > e.radius, ∀ B f a μ, SearchParameters D B f (e.outerTail R)ᶜ a μ →
      ∀ (σ : HorizonSign) (k : ℝ) (H : Set M), -a < k → k < 0 → H ⊆ (e.outerTail R)ᶜ →
        SearchInterval D B σ μ a H → SmoothBarrierLaws D B σ k H

omit [ConnectedSpace M] in
theorem RestBarriers.generic (barriers : RestBarriers e)
    (sep : ∀ D : SmoothInitialData M, SupportClearance D) : GenericRestSearches e := by
  intro D E h R hr B f a μ hp σ k H hk hn hh hi hf
  exact (barriers D E h R hr B f a μ hp σ k H hk hn hh hi).generic (sep D) hk hn hi hf

theorem MarginalData.numerical_from_clearance (h : MarginalData data e)
    (q : ADMCharges (e.metricInCoordinates data) (e.tensorInCoordinates data))
    (barriers : RestBarriers e) (sep : ∀ D : SmoothInitialData M, SupportClearance D)
    (riemannian : HalfInequality.{u}) :
    penroseAreaRadius data.minimumSmoothEnclosingArea ≤ q.mass ∧
      (0 < penroseAreaRadius data.minimumSmoothEnclosingArea → ‖q.momentum‖ < q.energy) :=
  h.numerical_from_generic q (barriers.generic sep) riemannian

end JSPPenrose.FixedProfileJet.ExhaustionData
