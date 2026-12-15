import JSPPenrose.StripFrontier

/-! A common two-sided width where the strip reflection is a metric isometry and the other tensor vanishes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
    {p : M} {x : ℝ × S}
local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)

variable {U F V K O U' V' F' : Set M} {C κ d : ℝ}
    {altered : SmoothInitialData M} {r : ℝ} {e : OpenPartialHomeomorph M (ℝ × S)}

variable (L : SheetStrip data altered U F V C κ S)

variable {W : Set M} {q : M}


namespace SheetStrip

def room (r : ℝ) : Set M :=
  {p | p ∈ L.e.source ∧ (L.e p).1 ∈ Ioo (-1-r) (-1+r)}

theorem room_open (r : ℝ) : IsOpen (L.room r) :=
  L.e.continuousOn.isOpen_inter_preimage L.e.open_source
    (isOpen_Ioo.preimage continuous_fst)

structure RoomSize (r : ℝ) : Prop where
  positive : 0 < r
  small : r < 1
  width : r < L.d
  metric : ∀ p ∈ L.room r, FlipAgreement altered (stripTurn L.e) p

theorem room_size [CompactSpace S] : ∃ r : ℝ, L.RoomSize r := by
  let G := interior {p | FlipAgreement altered (stripTurn L.e) p}
  have ho : IsOpen (L.e.target ∩ (L.e.symm ⁻¹' G)) :=
    L.e.continuousOn_symm.isOpen_inter_preimage L.e.open_target isOpen_interior
  have hi : ({-1} : Set ℝ) ×ˢ (univ : Set S) ⊆ L.e.target ∩ (L.e.symm ⁻¹' G) := by
    intro x hx
    have ht : x.1 = -1 := hx.1
    have he := L.seam_box ht
    exact ⟨he,mem_interior_iff_mem_nhds.mpr (L.agreement _ (L.e.map_target he)
      (by rw [L.e.right_inv he]; exact ht))⟩
  obtain ⟨A,B,hA,_,ha,hb,hh⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ ho hi
  obtain ⟨t,ht,hu⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds (ha (mem_singleton (-1))))
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min ht (lt_min zero_lt_one L.positive))
  obtain ⟨ht',hv⟩ := lt_min_iff.mp hr'
  refine ⟨r,hr,(lt_min_iff.mp hv).1,(lt_min_iff.mp hv).2,?_⟩
  intro p hp
  have hm : (L.e p).1 ∈ A := by
    apply hu
    rw [Metric.mem_ball,Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith only [hp.2.1,ht'],by linarith only [hp.2.2,ht']⟩
  have hG : L.e.symm (L.e p) ∈ G := (hh (show L.e p ∈ A ×ˢ B from ⟨hm,hb (mem_univ _)⟩)).2
  rw [L.e.left_inv hp.1] at hG
  exact interior_subset hG

end SheetStrip

end JSPPenrose.FixedProfileJet.ExhaustionData
