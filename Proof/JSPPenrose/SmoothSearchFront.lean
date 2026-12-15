import JSPPenrose.SearchSurface
import JSPPenrose.SearchPairDomains

/-! An explicit regularity obligation for a signed search, allowing an empty region. -/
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


def SmoothSearchFront (A : Set M) : Prop :=
  A = ∅ ∨ (closure (interior A) = A ∧
    ∃ (S : Type u) (_ : TopologicalSpace S) (_ : ChartedSpace SurfacePoint S)
      (_ : IsManifold (𝓡 2) ∞ S) (_ : CompactSpace S) (_ : T2Space S) (_ : Nonempty S)
      (Y : EmbeddedSurface M S), frontier A = Set.range Y.map)

theorem SignedSearch.regular_front (hs : SignedSearch data B σ k μ H)
    (hf : SmoothSearchFront (supportRegion data σ.factor k H)) :
    RegularFront (supportRegion data σ.factor k H) := by
  intro p hp
  rcases hf with he|⟨hr,S,ts,cs,ms,ks,hs',ns,Y,he⟩
  · simp [he] at hp
  obtain ⟨z,rfl⟩ := he.subset hp
  have hi : ∀ z, (𝓡∂ 3).IsInteriorPoint (Y.map z) :=
    fun z => hs.interior_point (he.symm ▸ mem_range_self z)
  have h := Y.outwardDefiningFunction_spec _ hr he hi z
  obtain ⟨hg,hn,_,hz⟩ := h.self_of_nhds
  refine ⟨Y.outwardDefiningFunction _ hr he hi z,hg.of_le (by simp),hn,?_⟩
  filter_upwards [h] with q hq
  refine ⟨hq.1.continuousAt,?_⟩
  rw [hz.mp (mem_range_self z)]
  exact hq.2.2.1

def SearchRegularity (data : SmoothInitialData M)
    (B : ConnectedComponents (BoundaryPoint M) → HorizonSign) (K : Set M) (a μ : ℝ) : Prop :=
  ∀ (σ : HorizonSign) (k : ℝ) (H : Set M), -a ≤ k → k < 0 → H ⊆ K →
    SignedSearch data B σ k μ H → SmoothSearchFront (supportRegion data σ.factor k H)

end JSPPenrose.FixedProfileJet.ExhaustionData
