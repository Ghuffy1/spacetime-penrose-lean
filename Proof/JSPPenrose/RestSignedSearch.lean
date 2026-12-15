import JSPPenrose.RestBoundaryWall
import JSPPenrose.SupportMarginal
import JSPPenrose.SupportRightContinuity

/-! The largest signed region in a compact search domain, and contact from both sides of its free boundary. -/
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

variable {m : ℝ} [T2Space M]

variable {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
  {σ : HorizonSign} {a : ℝ} {U A H K : Set M}

variable {μ b l : ℝ}

structure SignedSearch (data : SmoothInitialData M)
    (B : ConnectedComponents (BoundaryPoint M) → HorizonSign)
    (σ : HorizonSign) (k μ : ℝ) (H : Set M) : Prop where
  compact : IsCompact H
  negative : k < 0
  margin : 0 < μ
  shifted : ∀ p ∈ H, μ ≤ constraintMargin (data.traceShift σ k) p
  contains : assigned σ B ⊆ interior (supportRegion data σ.factor k H)
  avoids : Disjoint (supportRegion data σ.factor k H) (assigned σ.opposite B)
  free : supportRegion data σ.factor k H ⊆ interior H

omit [T2Space M] in
theorem SignedSearch.compact_region (h : SignedSearch data B σ k μ H) :
    IsCompact (supportRegion data σ.factor k H) :=
  h.compact.of_isClosed_subset (supportRegion_closed _ _ _ _) (h.free.trans interior_subset)

omit [T2Space M] in
theorem SignedSearch.interior_point (h : SignedSearch data B σ k μ H)
    (hp : p ∈ frontier (supportRegion data σ.factor k H)) : (𝓡∂ 3).IsInteriorPoint p := by
  apply ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mpr
  intro hb
  have ht := (supportRegion_closed data σ.factor k H).frontier_subset hp
  exact (assigned_cover σ B hb).elim (fun h' => hp.2 (h.contains h'))
    (Set.disjoint_left.mp h.avoids ht)

theorem SignedSearch.inner (h : SignedSearch data B σ k μ H)
    (hp : p ∈ frontier (supportRegion data σ.factor k H))
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 f p)
    (hv : mvfderiv (I:=𝓡∂ 3) f p ≠ 0)
    (hi : ∀ᶠ z in 𝓝 p, f z ≤ f p → z ∈ supportRegion data σ.factor k H) :
    k ≤ lev data σ f p :=
  supportRegion_inner h.compact.isClosed
    (mem_interior_iff_mem_nhds.mp (h.free ((supportRegion_closed _ _ _ _).frontier_subset hp)))
    (h.interior_point hp) hp hf hv hi

omit [T2Space M] in
theorem SignedSearch.outer (h : SignedSearch data B σ k μ H)
    (hp : p ∈ frontier (supportRegion data σ.factor k H))
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 f p)
    (hv : mvfderiv (I:=𝓡∂ 3) f p ≠ 0)
    (hi : ∀ᶠ z in 𝓝 p, z ∈ supportRegion data σ.factor k H → f z ≤ f p) :
    lev data σ f p ≤ k :=
  (supportRegion_bound data σ.factor k H).maximum (h.interior_point hp)
    ((supportRegion_closed _ _ _ _).frontier_subset hp) hf hv (eventually_nhdsWithin_iff.mpr hi)

theorem SignedSearch.shield (h : SignedSearch data B σ k μ H) (hc : IsCompact A)
    (he : Disjoint A (supportRegion data σ.factor k H)) :
    ∃ δ > (0:ℝ), ∀ l ≤ k + δ, Disjoint A (supportRegion data σ.factor l H) :=
  supportRegion_right h.compact.isClosed hc he

end JSPPenrose.FixedProfileJet.ExhaustionData
