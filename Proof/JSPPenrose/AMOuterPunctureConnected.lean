import JSPPenrose.AMOuterPunctureChart

/-! The closed retained side in a connected manifold is connected whenever the level is connected. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
open SmoothInitialData RestCorrection Robinson
variable {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d : SmoothInitialData X} {e : AsymptoticEnd X}
    {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

namespace NullEnd
open Cuts
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

open scoped Matrix.Norms.Elementwise RealInnerProductSpace
variable {c : SmoothCoordinateChart X} {f g : X → ℝ} {p : X} {x y z : SpatialPoint}
    {s t r a : ℝ}
local notation "V" => SpatialPoint
local notation "I₃" => (𝓡∂ 3)
local notation "I₁" => 𝓘(ℝ,ℝ)

namespace Puncture

variable [ConnectedSpace X]

theorem one_piece (hf : Continuous f) (hl : {p | f p = 0}.Nonempty)
    {A B : Set X} (ha : IsClosed A) (hb : IsClosed B) (hc : {p | 0 ≤ f p} ⊆ A ∪ B)
    (hd : Disjoint A B) (hs : {p | f p = 0} ⊆ A) :
    {p | 0 ≤ f p} ⊆ A := by
  let K := {p | 0 ≤ f p} ∩ B
  have hk : IsClosed K := (isClosed_le continuous_const hf).inter hb
  have ho : K = {p | 0 < f p} ∩ Aᶜ := by
    ext p
    constructor
    · rintro ⟨hp,h⟩
      have hn := fun ht => disjoint_left.mp hd ht h
      exact ⟨lt_of_le_of_ne hp (fun he => hn (hs he.symm)),hn⟩
    · rintro ⟨hp,h⟩
      have hp' : 0 ≤ f p := (show 0 < f p from hp).le
      exact ⟨hp',(hc hp').resolve_left h⟩
  have hu : IsOpen K := ho.symm ▸ (isOpen_lt continuous_const hf).inter ha.isOpen_compl
  rcases isClopen_iff.mp ⟨hk,hu⟩ with h|h
  · intro p hp
    exact (hc hp).resolve_right (fun h' => (show p ∈ (∅ : Set X) from h.subset ⟨hp,h'⟩).elim)
  obtain ⟨p,hp⟩ := hl
  exact (disjoint_left.mp hd (hs hp) (show p ∈ K from h.symm.subset trivial).2).elim

theorem connected (P : Section X) (hl : IsConnected {p | P.f p = 0}) :
    ConnectedSpace P.Outside ∧ ((𝓡∂ 3).boundary P.Outside).Nonempty := by
  have hs : {p | P.f p = 0} ⊆ {p | 0 ≤ P.f p} := fun _ hp => le_of_eq (Eq.symm hp)
  constructor
  · change ConnectedSpace {p | 0 ≤ P.f p}
    rw [← isConnected_iff_connectedSpace]
    refine ⟨hl.nonempty.mono hs,(isPreconnected_iff_subset_of_fully_disjoint_closed P.closed).mpr ?_⟩
    intro A B ha hb hc hd
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hl.isPreconnected A B ha hb
        (hs.trans hc) (by rw [hd.inter_eq,inter_empty]) with h|h
    · exact Or.inl (one_piece P.smooth.continuous hl.nonempty ha hb hc hd h)
    exact Or.inr (one_piece P.smooth.continuous hl.nonempty hb ha
      (hc.trans (union_comm A B).subset) hd.symm h)
  obtain ⟨p,hp⟩ := hl.nonempty
  exact ⟨⟨p,hs hp⟩,(P.boundary _).mpr hp⟩

end Puncture

end NullEnd
end JSPPenrose.FixedProfileJet.ExhaustionData
