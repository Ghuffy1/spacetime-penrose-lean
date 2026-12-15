import JSPPenrose.StripDifferential

/-! The support of the deformation is a compact band in one product collar, which may have several connected components. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


variable {M N X : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X]
  {Ω : Set M} {g : ℝ → ℝ} {κ : ℝ}

structure CollarStrip (Ω : Set M) (X : Type*) [TopologicalSpace X] where
  e : OpenPartialHomeomorph M (ℝ × X)
  B : ℝ
  d : ℝ
  left : 0 < B
  right : 0 < d
  box : Icc (-B) d ×ˢ (univ : Set X) ⊆ e.target
  room : ∀ p ∈ closure Ω, p ∈ e.source → -B < (e p).1

variable (A : CollarStrip Ω X) {p : M}

def CollarStrip.band : Set M :=
  A.e.symm '' (Icc (-A.B) A.d ×ˢ (univ : Set X))

theorem CollarStrip.compact [CompactSpace X] : IsCompact A.band :=
  (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
    (A.e.continuousOn_symm.mono A.box)

theorem CollarStrip.mem_iff : p ∈ A.band ↔
    p ∈ A.e.source ∧ (A.e p).1 ∈ Icc (-A.B) A.d := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    have he := A.box hu
    exact ⟨A.e.map_target he,by rw [A.e.right_inv he]; exact hu.1⟩
  · intro h
    exact ⟨A.e p,⟨h.2,mem_univ _⟩,A.e.left_inv h.1⟩

theorem CollarStrip.inner (hp : p ∈ closure Ω) (ha : p ∈ A.band)
    (hu : (A.e p).1 < A.d) : p ∈ interior A.band := by
  obtain ⟨hs,_⟩ := A.mem_iff.mp ha
  have hc := (A.e.continuousAt hs).fst
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [A.e.open_source.mem_nhds hs,hc.eventually_mem
    (Ioo_mem_nhds (A.room p hp hs) hu)] with q h₁ h₂
  exact A.mem_iff.mpr ⟨h₁,h₂.1.le,h₂.2.le⟩

def CollarStrip.move (g : ℝ → ℝ) (p : M) : M := by
  classical
  exact if p ∈ A.band then A.e.symm (g (A.e p).1,(A.e p).2) else p

theorem CollarStrip.move_in (ha : p ∈ A.band) :
    A.move g p = A.e.symm (g (A.e p).1,(A.e p).2) := by
  classical
  rw [move,ite_eq_left ha]

theorem CollarStrip.move_out (ha : p ∉ A.band) : A.move g p = p := by
  classical
  rw [move,ite_eq_right ha]

theorem CollarStrip.move_mem (h : StripMap A.B A.d κ g) (ha : p ∈ A.band) :
    (g (A.e p).1,(A.e p).2) ∈ Icc (-A.B) A.d ×ˢ (univ : Set X) := by
  obtain ⟨_,hl,hr⟩ := A.mem_iff.mp ha
  have hv := h.range hl hr
  exact ⟨⟨(neg_nonpos.mpr A.left.le).trans hv.1.le,hv.2⟩,mem_univ _⟩

theorem CollarStrip.move_band (h : StripMap A.B A.d κ g) (ha : p ∈ A.band) :
    A.move g p ∈ A.band := ⟨_,A.move_mem h ha,(A.move_in ha).symm⟩

theorem CollarStrip.move_fixed (h : StripMap A.B A.d κ g) (hp : p ∈ closure Ω)
    (ho : p ∉ interior A.band) : A.move g p = p := by
  by_cases ha : p ∈ A.band
  · have h' : A.d ≤ (A.e p).1 := le_of_not_gt fun ht => ho (A.inner hp ha ht)
    rw [A.move_in ha,h.right _ h',Prod.mk.eta,A.e.left_inv (A.mem_iff.mp ha).1]
  exact A.move_out ha

end JSPPenrose.FixedProfileJet.ExhaustionData
