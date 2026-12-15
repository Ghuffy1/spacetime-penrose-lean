import JSPPenrose.BrayHalfOuterTail

/-! A maximal body of nonnegative expansion bound leaves no diffuse residual
in the exterior. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfOuterBoundMeas : MeasurableSpace M := borel M
local instance BrayHalfOuterBoundBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


variable {H O : Set M} {k E : ℝ}


omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem frontier_sdiff_subset (hk : IsClosed K) (hs : frontier Ω ⊆ K) :
    frontier (Ω \ K) ⊆ K := by
  intro p hp
  by_contra hn
  have hi : p ∈ interior Ω := by
    by_contra h
    exact hn (hs ⟨closure_mono sdiff_subset hp.1,h⟩)
  exact hp.2 (mem_interior_iff_mem_nhds.mpr (inter_mem (mem_interior_iff_mem_nhds.mp hi)
    (hk.isOpen_compl.mem_nhds hn)))

theorem union_expansion [SigmaCompactSpace M]
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) (hz : ∀ x, D.secondFundamentalForm x = 0)
    (hb : ExpansionBound D 0 k K) (hk : 0 ≤ k) (hs : frontier W ⊆ K) :
    ExpansionBound D 0 k (K ∪ enclosed D W) := by
  apply expansion_of_frontier
  intro x hx _
  by_cases he : x ∈ K
  · exact (hb.point he).enlarge (Eventually.of_forall fun _ ha => Or.inl ha)
  have hn : x ∉ frontier W := fun h => he (hs h)
  obtain ⟨hr,hc⟩ := (hx.resolve_left he).resolve_left hn
  have hw : W ∈ 𝓝 x :=
    mem_interior_iff_mem_nhds.mp (by by_contra ha; exact hn ⟨hc,ha⟩)
  exact ((residual_bound hi hz 0 hw hr).mono_level hk).enlarge
    ((eventually_mem_set.mpr hw).mono fun _ hy h' => Or.inr (Or.inr ⟨h',subset_closure hy⟩))

theorem exterior_control [SigmaCompactSpace M]
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) (hz : ∀ x, D.secondFundamentalForm x = 0)
    (hc : IsClosed O) (hk : 0 ≤ k) (he : K = supportRegion D 0 k O)
    (hs : frontier Ω ⊆ K) (hh : enclosed D (Ω \ K) ⊆ O) :
    ∀ w : M → ℝ, Continuous w → HasCompactSupport w → tsupport w ⊆ Ω \ K →
      Controlled D (Ω \ K) (fun _ => 1) w := by
  have hclosed : IsClosed K := he.symm ▸ supportRegion_closed _ _ _ _
  have hbound : ExpansionBound D 0 k K := he.symm ▸ supportRegion_bound _ _ _ _
  have hsub : K ⊆ O := he.symm ▸ supportRegion_subset _ _ _ hc
  have hu := union_expansion hi hz hbound hk (frontier_sdiff_subset hclosed hs)
  have ht : K ∪ enclosed D (Ω \ K) ⊆ K :=
    he.symm ▸ hu.subset_region (hclosed.union (enclosed_closed _ _)) (union_subset hsub hh)
  exact fun w hw hcomp hw' => controlled_off_enclosed hw hcomp fun _ hx =>
    ⟨hw' hx,fun hn => (hw' hx).2 (ht (Or.inr hn))⟩

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

