import JSPPenrose.SupportGluing
import JSPPenrose.SupportCollarMaximum

/-! The two collar comparisons and the unchanged exterior exclude negative support sets after a small increase of the original threshold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison


open CompactFlatHessian IntrinsicFixedProfileSecondMap


open Exterior
variable {c : SmoothCoordinateChart M} {f : M → ℝ} {y : SpatialPoint}
  {s k : ℝ} {Ω D : Set M} {p : M}

variable {E K : Set M} {φ : SpatialPoint → ℝ}

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {base : SmoothInitialData N} {e : SmoothCoordinateChart N}
  {L : Set M} {F A H : Set N}

variable {b δ : ℝ}

/-- The original search is inside H. The protected compact set F lies outside the original region.
    On the modified side Z cuts off the ends, E consists of the opposite collars, and C consists of
    the collars with the chosen sign. Points outside C pass to F through the retained set L. -/
structure CollarComparison (data : SmoothInitialData M) (Ω : Set M) (base : SmoothInitialData N)
    (H F : Set N) (s k b : ℝ) where
  P : CommonPatch data base
  Z : Set M
  E : Set M
  C : Set M
  L : Set M
  A : Set N
  open_cut : IsOpen Z
  closed_other : IsClosed E
  closed_retained : IsClosed L
  closed_original : IsClosed A
  original_subset : A ⊆ H
  original_expansion : ExpansionBound base s b A
  outer : LeafBarrier data s k Ω Zᶜ
  opposite : LeafBarrier data s k Ω E
  own : LeafBarrier data s k C C
  unchanged : ∀ p ∈ (Ω ∩ Z) \ E, p ∈ L → p ∈ P.map.source ∧ P.map p ∈ H
  rim : ∀ p ∈ (Ω ∩ Z) \ E, p ∈ L → P.map p ∉ A → L ∈ 𝓝 p
  cover : ∀ p ∈ (Ω ∩ Z) \ E, p ∉ C → p ∈ L ∧ P.map p ∈ F

theorem CollarComparison.excludes [T2Space N] (R : CollarComparison data Ω base H F s k b)
    (hkb : k ≤ b) (he : Disjoint F (supportRegion base s b H)) :
    ¬ NegativeSupportSet data s k Ω := by
  rintro ⟨D,hd,hc,hi,h⟩
  have ht := R.outer.excludes h hi (hc.inter_right R.open_cut.isClosed_compl)
  have ho := R.opposite.excludes h hi (hc.inter_right R.closed_other)
  have hD : D ⊆ (Ω ∩ R.Z) \ R.E := fun p hp =>
    ⟨⟨hi hp,not_not.mp (Set.disjoint_left.mp ht hp)⟩,Set.disjoint_left.mp ho hp⟩
  have hm (p : M) (hp : p ∈ D ∩ R.L) := R.unchanged p (hD hp.1) hp.2
  have hg := R.P.glued_subset (L:=R.L) R.original_expansion (h.mono_level hkb)
    (fun _ hp => (hm _ hp).1) (fun _ hp => R.rim _ (hD hp.1) hp.2)
    hc R.closed_retained R.closed_original R.original_subset (fun _ hp => (hm _ hp).2)
  have hC : D ⊆ R.C := by
    intro p hp
    by_contra hn
    obtain ⟨hl,hf⟩ := R.cover p (hD hp) hn
    exact Set.disjoint_left.mp he hf (hg (Or.inr ⟨p,⟨hp,hl⟩,rfl⟩))
  exact hd.ne_empty (R.own.empty h hC hc)

theorem collar_threshold [T2Space N] (hH : IsClosed H) (hF : IsCompact F)
    (hex : Disjoint F (supportRegion base s b H)) :
    ∃ δ > (0:ℝ), ∀ k ≤ b, ∀ Ω : Set M, ∀ data : SmoothInitialData M,
      CollarComparison data Ω base H F s k (b+δ) → ¬ NegativeSupportSet data s k Ω := by
  obtain ⟨δ,hδ,h⟩ := supportRegion_right hH hF hex
  exact ⟨δ,hδ,fun _ hk _ _ R => R.excludes
    (hk.trans (le_add_of_nonneg_right hδ.le)) (h _ le_rfl)⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
