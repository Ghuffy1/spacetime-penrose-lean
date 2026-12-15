import JSPPenrose.SmoothWindowCover

/-! Make the zero set regular in a compact transition zone without changing either plateau. -/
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
variable [SigmaCompactSpace M] {c : SmoothCoordinateChart M} {g : M → ℝ}


theorem regularize (data : SmoothInitialData M) (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f)
    (hA : IsCompact A) (ho : IsOpen U) (hi : U ⊆ A ∩ (𝓡∂ 3).interior M)
    (hz : {p | f p = 0} ⊆ U) :
    ∃ g : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g ∧ EqOn g f Uᶜ ∧
      ∀ p, g p = 0 → mvfderiv (I:=𝓡∂ 3) g p ≠ 0 := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  have hc := hA.of_isClosed_subset (isClosed_eq hf.continuous continuous_const)
    (hz.trans (hi.trans inter_subset_left))
  obtain ⟨K,hK,ht,hK'⟩ := exists_compact_between hc ho hz
  have hr : RegularOn f (A \ interior K) := by
    intro p hp he
    exact (hp.2 (ht he)).elim
  obtain ⟨g,V,hg,he,hV,hsub,hreg⟩ := extend_compact data hK ho
    (subset_inter hK' (hK'.trans (hi.trans inter_subset_right)))
    f (A \ interior K) hf (hA.inter_right isOpen_interior.isClosed_compl) hr
  refine ⟨g,hg,he,?_⟩
  intro p hp
  have hpa : p ∈ A := by
    by_contra hx
    have hn : p ∉ U := fun hu => hx (hi hu).1
    exact hn (hz ((he hn).symm.trans hp))
  apply hreg p _ hp
  by_cases h : p ∈ interior K
  · exact hsub (Or.inr (interior_subset h))
  exact hsub (Or.inl ⟨hpa,h⟩)

end SmoothWindow

end JSPPenrose.FixedProfileJet.ExhaustionData
