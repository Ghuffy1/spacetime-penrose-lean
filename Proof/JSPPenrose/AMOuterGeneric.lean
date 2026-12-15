import JSPPenrose.AMOuterStrict

/-! At a free level the full weak support region is the closure of its interior. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


open TopologicalSpace
variable [T2Space M]
  {B : ConnectedComponents (BoundaryPoint M) → HorizonSign} {σ : HorizonSign} {μ b : ℝ}

theorem nested (hs : SignedSearch data B σ l μ D) (hl : l < k) :
    supportRegion data σ.factor l D ⊆ interior (supportRegion data σ.factor k D) :=
  strict_inside hl (supportRegion_closed _ _ _ _) (supportRegion_bound _ _ _ _)
    hs.free (fun _ h => hs.interior_point h)

/-- At a continuity level no extra sheets without an enclosed open side
can occur. The equality uses the actual interior of the weak region. -/
theorem regular_closed (hi : SearchInterval data B σ μ b D)
    (hk : -b < k) (hn : k < 0) (hf : FreeLevel data σ.factor k) :
    closure (interior (supportRegion data σ.factor k D)) = supportRegion data σ.factor k D := by
  have hs := hi _ hk.le hn
  refine Subset.antisymm (closure_minimal interior_subset (supportRegion_closed _ _ _ _))
    ((hf _ hs.compact_region hs.free).trans (closure_mono ?_))
  apply iUnion₂_subset
  intro l hl
  have h := max_lt hk hl
  exact (supportRegion_mono data σ.factor D (le_max_right (-b) l)).trans
    (nested (hi _ (le_max_left _ _) (h.trans hn)) h)

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
