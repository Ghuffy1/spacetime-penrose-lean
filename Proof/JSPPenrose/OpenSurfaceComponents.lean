import JSPPenrose.SearchSurface

/-! Gluing smooth scalar functions across the clopen components of a compact surface. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {S : Type*} [TopologicalSpace S]
    {c : OpenPartialHomeomorph (ℝ × S) M} {r t : ℝ}
    {σ : HorizonSign} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {A H : Set M} {μ : ℝ}

variable [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {Y : EmbeddedSurface M S} {N : Y.UnitNormalField (data.traceShift σ k)}

open TopologicalSpace EmbeddedSurface
variable {X : Y.UnitNormalField data} {U : Opens S} {z : U}
set_option maxHeartbeats 400000

namespace ComponentLapse

def part (i : ConnectedComponents S) : Opens S :=
  ⟨{y | ConnectedComponents.mk y = i},by
    let : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace SurfacePoint S
    exact ((isClopen_discrete ({i} : Set (ConnectedComponents S))).preimage
      ConnectedComponents.continuous_coe).isOpen⟩

instance part_connected (i : ConnectedComponents S) : ConnectedSpace (part i) := by
  obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe i
  have he : (part (ConnectedComponents.mk y) : Set S) = connectedComponent y := by
    ext z
    exact ConnectedComponents.coe_eq_coe'
  have hc : IsConnected (part (ConnectedComponents.mk y) : Set S) := by
    rw [he]
    exact isConnected_connectedComponent
  exact isConnected_iff_connectedSpace.mp hc

instance part_compact [CompactSpace S] (i : ConnectedComponents S) :
    CompactSpace (part i) := by
  let : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace SurfacePoint S
  exact isCompact_iff_compactSpace.mp
    ((isClopen_discrete ({i} : Set (ConnectedComponents S))).preimage
      ConnectedComponents.continuous_coe).isClosed.isCompact

def paste (f : ∀ i : ConnectedComponents S, part i → ℝ) (y : S) : ℝ :=
  f (ConnectedComponents.mk y) ⟨y,rfl⟩

omit [IsManifold (𝓡 2) ∞ S] in
theorem paste_eq (f : ∀ i : ConnectedComponents S, part i → ℝ)
    (i : ConnectedComponents S) (y : part i) : paste f y.val = f i y := by
  rcases y with ⟨y,hy⟩
  obtain rfl : ConnectedComponents.mk y = i := hy
  rfl

omit [IsManifold (𝓡 2) ∞ S] in
theorem paste_smooth (f : ∀ i : ConnectedComponents S, part i → ℝ)
    (hf : ∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f i)) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (paste f) := by
  intro y
  let i := ConnectedComponents.mk y
  let z : part i := ⟨y,rfl⟩
  apply (contMDiffAt_subtype_iff (I:=𝓡 2) (I':=𝓘(ℝ, ℝ)) (x:=z) (f:=paste f)).mp
  simp only [paste_eq]
  exact (hf i).contMDiffAt

omit [IsManifold (𝓡 2) ∞ S] in
theorem uniform_gap [CompactSpace S] [Nonempty S] (g : ConnectedComponents S → ℝ)
    (hg : ∀ i, 0 < g i) : ∃ m > (0:ℝ), ∀ i, m ≤ g i := by
  let : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace SurfacePoint S
  obtain ⟨i,_,hi⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_of_discreteTopology (f:=g)).continuousOn
  exact ⟨_,hg i,fun j => hi (mem_univ j)⟩

end ComponentLapse

end JSPPenrose.FixedProfileJet.ExhaustionData
