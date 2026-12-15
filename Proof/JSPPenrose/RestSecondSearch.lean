import JSPPenrose.RestFirstSearch

/-! The second signed search holds the whole first region fixed. A local defining function at each free point supplies the reversed barrier. -/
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

def RegularFront (A : Set M) : Prop :=
  ∀ p ∈ frontier A, ∃ g : M → ℝ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 g p ∧
    mvfderiv (I:=𝓡∂ 3) g p ≠ 0 ∧
    ∀ᶠ q in 𝓝 p, ContinuousAt g q ∧ (q ∈ A ↔ g q ≤ g p)

theorem SignedSearch.classical (h : SignedSearch data B σ k μ H)
    (hp : p ∈ frontier (supportRegion data σ.factor k H))
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 f p)
    (hv : mvfderiv (I:=𝓡∂ 3) f p ≠ 0)
    (he : ∀ᶠ z in 𝓝 p, z ∈ supportRegion data σ.factor k H ↔ f z ≤ f p) :
    lev data σ f p = k :=
  le_antisymm (h.outer hp hf hv (he.mono fun _ hz => hz.mp))
    (h.inner hp hf hv (he.mono fun _ hz => hz.mpr))

theorem SignedSearch.wall (h : SignedSearch data B σ k μ H)
    (hr : RegularFront (supportRegion data σ.factor k H)) :
    SearchWall data σ.factor k (supportRegion data σ.factor k H) := by
  intro z hz
  obtain ⟨g,hg,hv,he⟩ := hr _ hz
  refine ⟨h.interior_point hz,g,hg,hv,he.mono fun _ hq => hq.2.mpr,?_,
    (h.classical hz hg hv (he.mono fun _ hq => hq.2)).le⟩
  filter_upwards [he,eventually_eventually_nhds.mpr he] with q hq ht h'
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ht,hq.1.eventually_lt_const h'] with w hw hw'
  exact hw.2.mpr hw'.le

theorem SearchParameters.second_domain (h : SearchParameters data B f K a μ)
    (hs : SignedSearch data B .future b μ H)
    (hr : RegularFront (supportRegion data 1 b H)) :
    ∃ J ⊆ K, ∀ k : ℝ, -a ≤ k → k < 0 →
      SignedSearch data B .past k μ J ∧
      Disjoint (supportRegion data (-1) k J) (supportRegion data 1 b H) := by
  have hw : SearchWall data (-HorizonSign.past.factor) b (supportRegion data 1 b H) := by
    rw [show -HorizonSign.past.factor = HorizonSign.future.factor by norm_num [HorizonSign.factor]]
    exact hs.wall hr
  refine ⟨K \ interior (supportRegion data 1 b H),sdiff_subset,?_⟩
  intro k hl hk
  exact h.search (σ:=.past) (supportRegion_closed _ _ _ _) hs.contains
    hs.avoids.symm hw hl hk (by linarith [hs.negative])

end JSPPenrose.FixedProfileJet.ExhaustionData
