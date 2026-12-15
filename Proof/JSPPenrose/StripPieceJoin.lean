import JSPPenrose.StripExtension

/-! Assembly of two complementary sets of labels into a single product chart. -/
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

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace SurfacePoint Y]
    [TopologicalSpace X] [ChartedSpace SurfacePoint X]

variable {D D' : Set S}
    {P : StripPiece data altered U F V C κ S D}
    {Q : StripPiece data altered U' F' V' C κ S D'}
    {E : OpenPartialHomeomorph M (ℝ × S)}

namespace StripPiece
variable (P Q)

theorem joint_chart (hs : Disjoint V V') (hd : Disjoint D D') :
    ∃ e : OpenPartialHomeomorph M (ℝ × S),
      e.source = P.e.source ∪ Q.e.source ∧ e.target = P.e.target ∪ Q.e.target ∧
      StripExtension P e ∧ StripExtension Q e := by
  classical
  have h₁ := hs.mono P.location Q.location
  have h₂ : Disjoint P.e.target Q.e.target := Set.disjoint_left.mpr
    fun x hx hy => Set.disjoint_left.mp hd (P.target x hx) (Q.target x hy)
  refine ⟨P.e.disjointUnion Q.e h₁ h₂,rfl,rfl,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro p hp
    exact ite_eq_left hp
  · intro x hx
    exact ite_eq_left hx
  · intro p hp
    exact ite_eq_right (Set.disjoint_left.mp h₁.symm hp)
  intro x hx
  exact ite_eq_right (Set.disjoint_left.mp h₂.symm hx)

include P Q in
theorem combine (hs : Disjoint V V') (hd : Disjoint D D') (hall : D ∪ D' = univ)
    (hv : F ⊆ V) (hv' : F' ⊆ V') (ho : Fᶜ ⊆ U) (ho' : F'ᶜ ⊆ U') :
    Nonempty (SheetStrip data altered (U ∩ U') (F ∪ F') (V ∪ V') C κ S) := by
  classical
  obtain ⟨E,he,ht,h₁,h₂⟩ := P.joint_chart Q hs hd
  let d := min P.d Q.d
  have hl : d ≤ P.d := min_le_left _ _
  have hr : d ≤ Q.d := min_le_right _ _
  let γ := D.piecewise P.γ Q.γ
  have labels (z : S) : z ∈ D ∨ z ∈ D' := hall.symm.subset (mem_univ z)
  have lef {p : M} (hp : p ∈ P.e.source) : p ∈ U' ∧ p ∉ F' := by
    have hx : p ∉ F' := fun h => Set.disjoint_left.mp hs (P.location hp) (hv' h)
    exact ⟨ho' hx,hx⟩
  have rig {p : M} (hp : p ∈ Q.e.source) : p ∈ U ∧ p ∉ F := by
    have hx : p ∉ F := fun h => Set.disjoint_left.mp hs.symm (Q.location hp) (hv h)
    exact ⟨ho hx,hx⟩
  refine ⟨⟨E,d,γ,lt_min P.positive Q.positive,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [ht]
    intro x hx
    rcases labels x.2 with hz|hz
    · exact Or.inl (P.box ⟨⟨by linarith only [hx.1.1,hl],hx.1.2.trans hl⟩,hz⟩)
    exact Or.inr (Q.box ⟨⟨by linarith only [hx.1.1,hr],hx.1.2.trans hr⟩,hz⟩)
  · rw [he]; exact union_subset_union P.location Q.location
  · rw [he]; exact union_subset P.inside Q.inside
  · intro p hp
    rw [he] at hp
    exact (hp.elim (fun h => h₁.smooth h) (fun h => h₂.smooth h)).contMDiffWithinAt
  · intro x hx
    rw [ht] at hx
    exact (hx.elim (fun h => h₁.smooth_back h) (fun h => h₂.smooth_back h)).contMDiffWithinAt
  · intro p hp
    rw [he] at hp
    rcases hp with hp|hp
    · rw [h₁.forward hp,mem_inter_iff,and_iff_left (lef hp).1,P.region p hp]
    rw [h₂.forward hp,mem_inter_iff,and_iff_right (rig hp).1,Q.region p hp]
  · intro p hp
    rw [he] at hp
    rcases hp with hp|hp
    · rw [h₁.forward hp,mem_union,or_iff_left (lef hp).2,P.trapped p hp]
    rw [h₂.forward hp,mem_union,or_iff_right (rig hp).2,Q.trapped p hp]
  · rw [he]
    rintro p ⟨⟨hl',hr'⟩,hx|hx⟩
    · exact Or.inl (P.cover ⟨hl',hx⟩)
    exact Or.inr (Q.cover ⟨hr',hx⟩)
  · intro p hp
    rw [he] at hp
    exact hp.elim (fun hh => h₁.agreement hh) (fun hh => h₂.agreement hh)
  · intro x hx v
    rcases labels x.2 with hz|hz
    · rw [show γ x.2 = P.γ x.2 from ite_eq_left hz]
      exact h₁.attached hz hx v
    rw [show γ x.2 = Q.γ x.2 from ite_eq_right (Set.disjoint_left.mp hd.symm hz)]
    exact h₂.attached hz hx v
  intro x hx v
  rcases labels x.2 with hz|hz
  · rw [show γ x.2 = P.γ x.2 from ite_eq_left hz]
    exact h₁.original hz ⟨hx.1,hx.2.trans hl⟩ v
  rw [show γ x.2 = Q.γ x.2 from ite_eq_right (Set.disjoint_left.mp hd.symm hz)]
  exact h₂.original hz ⟨hx.1,hx.2.trans hr⟩ v

end StripPiece

end JSPPenrose.FixedProfileJet.ExhaustionData
