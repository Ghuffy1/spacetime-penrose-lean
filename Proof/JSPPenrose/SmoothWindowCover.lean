import JSPPenrose.SpatialRegularExtend

/-! Iterate affine perturbations over a compact subset of the manifold interior. -/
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


def Extends (U L : Set M) : Prop :=
  ∀ (f : M → ℝ) (A : Set M), ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f → IsCompact A → RegularOn f A →
    ∃ (g : M → ℝ) (B : Set M), ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g ∧ EqOn g f Uᶜ ∧
       IsCompact B ∧ A ∪ L ⊆ B ∧ RegularOn g B

theorem extend_compact (data : SmoothInitialData M) (hc : IsCompact K) (ho : IsOpen U)
    (hi : K ⊆ U ∩ (𝓡∂ 3).interior M) : Extends U K := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  refine hc.induction_on (p := Extends U) ?_ ?_ ?_ ?_
  · exact fun f A hf hA hr => ⟨f,A,hf,(fun _ _ => rfl),hA,by simp,hr⟩
  · intro V W h hW f A hf hA hr
    obtain ⟨g,B,hg,he,hB,hm,hg'⟩ := hW f A hf hA hr
    exact ⟨g,B,hg,he,hB,(union_subset_union Subset.rfl h).trans hm,hg'⟩
  · intro V W hV hW f A hf hA hr
    obtain ⟨g,B,hg,he,hB,hm,hg'⟩ := hV f A hf hA hr
    obtain ⟨j,C,hj,he',hC,hm',hj'⟩ := hW g B hg hB hg'
    refine ⟨j,C,hj,he'.trans he,hC,?_,hj'⟩
    rw [← union_assoc]
    exact (union_subset_union hm Subset.rfl).trans hm'
  intro p hp
  let c := interiorSmoothCoordinateChart p
  have hcp : p ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source (hi hp).2
  obtain ⟨L,hL,hl,hs⟩ := exists_compact_between isCompact_singleton
    (ho.inter c.chart.open_source) (singleton_subset_iff.mpr ⟨(hi hp).1,hcp⟩)
  refine ⟨L,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hl (mem_singleton p))),?_⟩
  intro f A hf hA hr
  obtain ⟨g,hg,he,hg'⟩ := regular_extend data hL ho hs hf hA hr
  exact ⟨g,A ∪ L,hg,he,hA.union hL,Subset.rfl,hg'⟩

end SmoothWindow

end JSPPenrose.FixedProfileJet.ExhaustionData
