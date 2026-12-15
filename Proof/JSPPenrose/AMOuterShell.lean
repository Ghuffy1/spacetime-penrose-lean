import JSPPenrose.AMOuterSheet

/-! Topological shell for sublevels of the interior capillary function. -/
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


variable [T2Space M] {I O H : Set M} {f : M → ℝ} {v : ℝ}

def band (I O : Set M) : Set M := O \ interior I

def filled (I O : Set M) (f : M → ℝ) (v : ℝ) : Set M :=
  I ∪ (O ∩ {p | f p ≤ v})

structure Shell (I O D H : Set M) : Prop where
  inner : IsCompact I
  outer : IsCompact O
  seed : I ⊆ D
  wall : D ⊆ interior O
  fits : O ⊆ H
  free : band I O ⊆ (𝓡∂ 3).interior M

theorem Shell.compact (h : Shell I O D H) : IsCompact (band I O) :=
  h.outer.diff isOpen_interior

structure Slice (I O D H : Set M) (f : M → ℝ) (v : ℝ) : Prop extends Shell I O D H where
  smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f
  negative : ∀ p ∈ band I O ∩ D, f p < v
  positive : ∀ p ∈ frontier O, v < f p
  regular : ∀ p ∈ band I O, f p = v → mvfderiv (I:=𝓡∂ 3) f p ≠ 0

theorem Slice.compact (h : Slice I O D H f v) : IsCompact (filled I O f v) :=
  h.inner.union (h.outer.inter_right (isClosed_le h.smooth.continuous continuous_const))

theorem Slice.inc (h : Slice I O D H f v) : filled I O f v ⊆ interior O := by
  rintro p (hp|⟨hp,hp'⟩)
  · exact h.wall (h.seed hp)
  · by_contra hn
    exact (h.positive p ⟨subset_closure hp,hn⟩).not_ge hp'

theorem Slice.contains (h : Slice I O D H f v) : D ⊆ interior (filled I O f v) := by
  intro p hp
  by_cases hh : p ∈ interior I
  · exact interior_mono subset_union_left hh
  have hn := h.negative p ⟨⟨interior_subset (h.wall hp),hh⟩,hp⟩
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [isOpen_interior.mem_nhds (h.wall hp),
    h.smooth.continuous.continuousAt.eventually (gt_mem_nhds hn)]
    with z hz hz' using Or.inr ⟨interior_subset hz,le_of_lt hz'⟩

theorem Slice.local_side (h : Slice I O D H f v) (hp : p ∉ I) (ho : p ∈ interior O) :
    ∀ᶠ z in 𝓝 p, z ∈ filled I O f v ↔ f z ≤ v := by
  filter_upwards [h.inner.isClosed.isOpen_compl.mem_nhds hp, isOpen_interior.mem_nhds ho] with z hi hz
  exact ⟨fun he => (he.resolve_left hi).2, fun he => .inr ⟨interior_subset hz,he⟩⟩

theorem Slice.front (h : Slice I O D H f v) (hp : p ∈ frontier (filled I O f v)) :
    p ∈ band I O ∧ f p = v ∧ (∀ᶠ z in 𝓝 p, z ∈ filled I O f v ↔ f z ≤ f p) := by
  have hmem := h.compact.isClosed.frontier_subset hp
  have hi : p ∉ I := fun hn => hp.2 (h.contains (h.seed hn))
  have hs := h.local_side hi (h.inc hmem)
  have he : f p = v := by
    refine (hs.self_of_nhds.mp hmem).eq_of_not_lt ?_
    intro hl
    apply hp.2
    refine mem_interior_iff_mem_nhds.mpr ?_
    filter_upwards [hs,h.smooth.continuous.continuousAt.eventually (gt_mem_nhds hl)] with z hz hz'
    exact hz.mpr (le_of_lt hz')
  exact ⟨⟨interior_subset (h.inc hmem),fun hh => hi (interior_subset hh)⟩,he,by rwa [he]⟩

theorem Slice.front_of_level (h : Slice I O D H f v) (hp : p ∈ band I O) (he : f p = v) :
    p ∈ frontier (filled I O f v) := by
  have hmem : p ∈ filled I O f v := .inr ⟨hp.1,he.le⟩
  have hi : p ∉ I := fun hn => (h.negative p ⟨hp,h.seed hn⟩).ne he
  refine ⟨subset_closure hmem,?_⟩
  intro hn
  have hm : IsLocalMax f p := by
    filter_upwards [h.local_side hi (h.inc hmem),isOpen_interior.mem_nhds hn] with z hz hz'
    exact (hz.mp (interior_subset hz')).trans_eq he.symm
  have hg := SmoothInitialData.mvfderiv_eq_zero_at_interior_minimum (fun q => - f q)
    (h.smooth.neg.mdifferentiableAt (by simp)) (h.free hp) hm.neg
  rw [mvfderiv_fun_neg, neg_eq_zero] at hg
  exact h.regular p hp he hg

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
