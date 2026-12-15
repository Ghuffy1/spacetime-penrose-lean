import JSPPenrose.StripPieceJoin
import JSPPenrose.RealizedStrip

/-! Both signs share one width and a single compact manifold of labels. -/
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

variable {Z G : SmoothInitialData M} {F O : Set M}

variable {U' F' : Set M}

omit [T2Space M] in
theorem HasSheetStrip.combine (h : HasSheetStrip data Z U F V C κ)
    (h' : HasSheetStrip data Z U' F' W C κ) (hs : Disjoint V W)
    (hv : F ⊆ V) (hw : F' ⊆ W) (ho : Fᶜ ⊆ U) (ho' : F'ᶜ ⊆ U') :
    HasSheetStrip data Z (U ∩ U') (F ∪ F') (V ∪ W) C κ := by
  obtain ⟨S,ts,cs,ms,ks,t2s,ns,⟨L⟩⟩ := h
  obtain ⟨Y,ty,cy,my,ky,t2y,ny,⟨R⟩⟩ := h'
  let j : SurfaceLabel S (S ⊕ Y) := SurfaceLabel.inl Y
  let i : SurfaceLabel Y (S ⊕ Y) := SurfaceLabel.inr Y S
  have hd : Disjoint j.j.target i.j.target := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have he : Sum.inl (j.j.symm x) = Sum.inr (i.j.symm x) :=
      (j.j.right_inv hx).trans (i.j.right_inv hy).symm
    contradiction
  have hall : j.j.target ∪ i.j.target = univ := by
    apply eq_univ_of_forall
    rintro (x|x)
    · exact Or.inl (j.range x)
    exact Or.inr (i.range x)
  refine ⟨S ⊕ Y,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,?_⟩
  exact (L.relabel j).combine (R.relabel i) hs hd hall hv hw ho ho'

end JSPPenrose.FixedProfileJet.ExhaustionData
