import JSPPenrose.SmoothWindowProblem

/-! Place a strict exterior barrier outside a compact search region and preserve its prescribed level inside. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


universe u
open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M} {f : M → ℝ} {p : M}
    {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {H A K V W U : Set M} {σ : HorizonSign} {k a b μ χ η ε Δ cap C κ : ℝ}

open NormalCollarData EmbeddedSurface EmbeddedSurface.UnitNormalField

variable [T2Space M]

open TopologicalSpace

variable {D E Z T G : Set M} {s t : ℝ}


open Function SmoothInitialData
namespace SmoothWindow
variable {c : SmoothCoordinateChart M} {g : M → ℝ}

variable {u v j : M → ℝ}

variable [SigmaCompactSpace M]


theorem separate_cut (data : SmoothInitialData M)
    (hc : IsCompact Z) (ha : assigned σ B ⊆ Z) (ho : IsOpen V)
    (hz : Z ⊆ V) (hd : Disjoint V (assigned σ.opposite B)) :
    ∃ g, Separates B σ g ∧ Z ⊆ {p | g p < 0} ∧ body g ⊆ V := by
  have hi : V \ Z ⊆ (𝓡∂ 3).interior M := by
    intro p hp
    apply ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mpr
    intro hb
    exact (assigned_cover σ B hb).elim (fun hh => hp.2 (ha hh)) (Set.disjoint_left.mp hd hp.1)
  obtain ⟨g,hg,h₁,h₂⟩ := between data hc ho hz hi
  exact ⟨g,⟨hg,ha.trans h₁,hd.mono_left h₂⟩,h₁,h₂⟩

theorem outer_problem (hc : IsCompact Z) (ha : assigned σ B ⊆ Z)
    (hz : Z ⊆ interior H) (hd : Disjoint Z (assigned σ.opposite B))
    (hi : StrictInner data B σ (fun _ => k)) :
    ∃ g u, Problem data B σ g u ∧ Z ⊆ interior (body g) ∧ body g ⊆ interior H ∧
      (∀ p ∈ Z, u p = k) ∧ ∀ p, u p ≤ k := by
  have ho := (assigned_compact data σ.opposite B).isClosed.isOpen_compl
  obtain ⟨g,hg,hs,hg'⟩ := separate_cut data hc ha (isOpen_interior.inter ho)
    (subset_inter hz fun _ hp => Set.disjoint_left.mp hd hp)
    (Set.disjoint_left.mpr fun _ hp => hp.2)
  obtain ⟨j,hj,hn,he,hb⟩ := wall_forcing hg.toCut data σ k hc.isClosed.isOpen_compl
    (by intro p hp hp'; exact (show g p < 0 from hs hp').ne hp)
  have hu (p) (hp : p ∈ Z) : k - j p = k := by rw [he p (not_not.mpr hp), sub_zero]
  refine ⟨g,fun p => k-j p,⟨hg,contMDiff_const.sub hj,?_,fun p hp => (hb p hp).1⟩,
    by rwa [hg.toCut.inside data],hg'.trans inter_subset_left,hu,fun p => sub_le_self _ (hn p)⟩
  intro z hz
  exact (hi z hz).trans_eq (hu _ (ha ⟨z,hz,rfl⟩)).symm

end SmoothWindow

end JSPPenrose.FixedProfileJet.ExhaustionData
