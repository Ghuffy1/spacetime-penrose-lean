import JSPPenrose.BrayHalfThinWall
import JSPPenrose.BrayHalfSmallTensor

/-! Two disjoint minimal levels yield thin disjoint walls with opposite prescribed trace. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Surf

open Bundle FiberBundle Filter Manifold Module Set
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

open FixedProfileJet FixedProfileJet.ExhaustionData TopologicalSpace
variable {D : SmoothInitialData M} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {σ : HorizonSign} {k μ : ℝ} {H : Set M} {Y : EmbeddedSurface M S}
    {N : Y.UnitNormalField (D.traceShift σ k)} {θ : M → M → ℝ} {γ : Rectangle.Plane → M}

variable {u f : M → ℝ} {p : M} {A C W K L : Set M} {t δ ε : ℝ}
open SmoothInitialData


theorem Thin.wall [T2Space M] (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u) (h : Thin D K δ) (hc : IsCompact K)
    (s : ℝ) (hs : ∀ p ∈ K, s * u p = 1) (ε : ℝ) :
    SearchWall ((trace_data D hu).affineSecondFundamental ε 0) s (δ-ε) K := by
  intro p hp
  obtain ⟨g,hg,hr,h₁,h₂,h₃⟩ := h p hp
  refine ⟨hi p,g,hg,hr,h₁,h₂,?_⟩
  rw [trace_level D hu ε hr]
  change D.levelMeanCurvature g p + s * -(ε * u p) ≤ _
  calc
    _ = D.levelMeanCurvature g p - ε * (s * u p) := by ring
    _ ≤ _ := by rw [hs p (hc.isClosed.frontier_subset hp),mul_one]; linarith only [h₃]

theorem split_trace [T2Space M] [CompactSpace M] (ha : IsCompact A) (hc : IsCompact C)
    (hd : Disjoint A C) :
    ∃ u : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u ∧
      A ⊆ interior {p | u p = 1} ∧ C ⊆ interior {p | u p = -1} := by
  obtain ⟨g,hg₀,hg₁,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ 3)
    hc.isClosed ha.isClosed hd.symm (n := (⊤ : ℕ∞))
  refine ⟨fun p => 2 * g p - 1,(contMDiff_const.mul g.contMDiff).sub contMDiff_const,?_,?_⟩
  · intro p hp
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hg₁.filter_mono (nhds_le_nhdsSet hp)] with q hq
    norm_num [hq]
  intro p hp
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hg₀.filter_mono (nhds_le_nhdsSet hp)] with q hq
  simp [hq]

end JSPPenrose.BrayHalf.Surf
