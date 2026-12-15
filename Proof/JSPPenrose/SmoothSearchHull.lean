import JSPPenrose.GenericReduction

/-! Separating the smooth barrier problem from the comparison of compact sets by exterior supports. -/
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


/-- At each free face the smooth test is taken in any chart meeting the face. -/
def LowerFaceTest (data : SmoothInitialData M) (s k : ℝ) (E Z : Set M) : Prop :=
  ∀ (c : SmoothCoordinateChart M) (x : SpatialPoint), x ∈ c.chart.target →
    c.chart.symm x ∈ frontier E → c.chart.symm x ∈ Z →
    ∃ φ : SpatialPoint → ℝ, ContDiffAt ℝ 2 φ x ∧ grad φ x ≠ 0 ∧ φ x = 0 ∧
      (∀ᶠ y in 𝓝 x, c.chart.symm y ∈ E → φ y ≤ 0) ∧
      k ≤ chartExpansion data c s φ x

def SupportClearance (data : SmoothInitialData M) : Prop :=
  ∀ (s t k : ℝ) (D Z : Set M), t < k → IsCompact D → ExpansionBound data s t D →
    frontier D ⊆ (𝓡∂ 3).interior M → D ⊆ interior Z →
    ∃ U : Set M, IsOpen U ∧ D ⊆ U ∧ ∀ E, IsClosed E → D ⊆ interior E →
      LowerFaceTest data s k E Z → U ⊆ interior E

structure SmoothRegionFor (B : ConnectedComponents (BoundaryPoint M) → HorizonSign)
    (σ : HorizonSign) (H E : Set M) : Prop where
  compact : IsCompact E
  free : E ⊆ interior H
  contains : assigned σ B ⊆ interior E
  avoids : Disjoint E (assigned σ.opposite B)
  surface : SmoothSearchFront E

/-- Two smooth barrier conclusions. The second allows a prescribed inner
obstacle with a change of expansion supported near it. Neither clause
uses an exterior-support test on a nonsmooth set. -/
structure SmoothBarrierLaws (data : SmoothInitialData M)
    (B : ConnectedComponents (BoundaryPoint M) → HorizonSign)
    (σ : HorizonSign) (k : ℝ) (H : Set M) : Prop where
  maximum : ∃ E, SmoothRegionFor B σ H E ∧ ExpansionBound data σ.factor k E ∧
    ∀ G, SmoothRegionFor B σ H G → ExpansionBound data σ.factor k G → G ⊆ E
  surround : ∀ T Z V : Set M, IsCompact T → IsCompact Z →
    assigned σ B ⊆ interior T → Disjoint Z (assigned σ.opposite B) →
    Z ⊆ interior H → IsOpen V → T ⊆ V → V ⊆ interior Z →
    ∃ E, SmoothRegionFor B σ H E ∧ T ⊆ interior E ∧ LowerFaceTest data σ.factor k E Z ∧
      ∀ p ∈ E, p ∈ frontier E → p ∉ V → BoundAt data σ.factor k E p

theorem SignedSearch.thick_room (hs : SignedSearch data B σ t μ H) :
    ∃ Z : Set M, IsCompact Z ∧ supportRegion data σ.factor t H ⊆ interior Z ∧
      Disjoint Z (assigned σ.opposite B) ∧ Z ⊆ interior H := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  have ho := (assigned_compact data σ.opposite B).isClosed.isOpen_compl
  obtain ⟨Z,hz,hi,hh⟩ := exists_compact_between hs.compact_region (isOpen_interior.inter ho)
    (subset_inter hs.free fun _ hp => Set.disjoint_left.mp hs.avoids hp)
  exact ⟨Z,hz,hi,Set.disjoint_left.mpr fun _ hp => (hh hp).2,hh.trans inter_subset_left⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
