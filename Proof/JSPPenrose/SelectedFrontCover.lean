import JSPPenrose.SelectedStrip

/-! The old exterior is still inside the open modified sheet at every old frontier point. -/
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

variable (P : SelectedPair data B K b μ C)

variable {G : SmoothInitialData M} {F U' : Set M}

theorem BandModel.contains_front (h : BandModel data σ k Δ a μ η ε H G U F) :
    frontier (supportRegion data σ.factor k H) ⊆ U := by
  cases h with
  | empty _ => exact subset_univ _
  | @tapered S ts cs ms ks hs ns Y X T R D cap hr hw hD J =>
    rw [J.represents.frontier]
    rintro _ ⟨z,rfl⟩
    rw [← T.zero z]
    have hx := T.chart.map_source (T.zero_mem z)
    apply (J.represents.sheet_iff hx).mpr
    change -J.profile.depth (T.chart.symm _).2 < (T.chart.symm _).1
    rw [T.chart.left_inv (T.zero_mem z)]
    exact neg_lt_zero.mpr (J.profile.depth_pos z)

theorem BandModel.contains_closure (h : BandModel data σ k Δ a μ η ε H G U F) :
    closure (supportRegion data σ.factor k H)ᶜ ⊆ U := by
  rw [closure_compl]
  intro p hp
  by_cases hx : p ∈ supportRegion data σ.factor k H
  · exact h.contains_front ⟨subset_closure hx,hp⟩
  exact h.outside hx

theorem SelectedPair.contains_closure : closure P.trappedᶜ ⊆ P.region :=
  subset_inter ((closure_mono (compl_subset_compl.mpr subset_union_left)).trans
    P.first.model.contains_closure) ((closure_mono (compl_subset_compl.mpr subset_union_right)).trans
      P.second.model.contains_closure)

end JSPPenrose.FixedProfileJet.ExhaustionData
