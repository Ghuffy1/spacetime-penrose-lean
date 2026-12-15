import JSPPenrose.AMOuterFoldPatch
import JSPPenrose.IntegrableConstraints

/-! An inequality of three volume densities near each point extends to integrals on arbitrary measurable subsets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace AMOuter

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D D₁ D₂ : SmoothInitialData M} {c : SmoothCoordinateChart M} {f g h : M → ℝ}
  {K W A T : Set M}

open scoped Matrix.Norms.Elementwise RealInnerProductSpace
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

theorem integral_band_three (D D₁ D₂ : SmoothInitialData M)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (hK : IsCompact K) (hW : MeasurableSet W) (hs : W ⊆ K)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hloc : ∀ p ∈ K, ∃ c : SmoothCoordinateChart M, p ∈ c.chart.source ∧
      ∀ᶠ q in 𝓝 p, q ∈ W → c.volumeDensity D (c.chart q) * f q ≤
        c.volumeDensity D₁ (c.chart q) * g q + c.volumeDensity D₂ (c.chart q) * h q) :
    (∫ p in W, f p ∂D.volume) ≤ (∫ p in W, g p ∂D₁.volume) + ∫ p in W, h p ∂D₂.volume := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  let Q (T : Set M) := ∃ A : Set M, IsOpen A ∧ T ⊆ A ∧ ∀ U : Set M, MeasurableSet U →
    U ⊆ W → U ⊆ A → (∫ p in U, f p ∂D.volume) ≤
      (∫ p in U, g p ∂D₁.volume) + ∫ p in U, h p ∂D₂.volume
  suffices hq : Q K by
    obtain ⟨A,_,hA,ha⟩ := hq
    exact ha W hW Subset.rfl (hs.trans hA)
  refine hK.induction_on (p:=Q) ?_ ?_ ?_ ?_
  · exact ⟨∅,isOpen_empty,Subset.rfl,fun U _ _ he => by simp [eq_empty_of_subset_empty he]⟩
  · rintro U V hv ⟨A,ho,ha,hc⟩
    exact ⟨A,ho,hv.trans ha,hc⟩
  · rintro U V ⟨A,ho,ha,hc⟩ ⟨B,hb,ht,hd⟩
    refine ⟨A ∪ B,ho.union hb,union_subset_union ha ht,?_⟩
    intro T hm hw hT
    have hm' := ho.measurableSet
    have hleft := hc (T ∩ A) (hm.inter hm') (inter_subset_left.trans hw) inter_subset_right
    have hright := hd (T \ A) (hm.diff hm') (sdiff_subset.trans hw)
      (fun _ h => (hT h.1).resolve_left h.2)
    have hf' := (D.continuous_integrableOn_compact hf hK).mono_set (hw.trans hs)
    have hg' := (D₁.continuous_integrableOn_compact hg hK).mono_set (hw.trans hs)
    have hh' := (D₂.continuous_integrableOn_compact hh hK).mono_set (hw.trans hs)
    rw [← integral_inter_add_sdiff hm' hf',← integral_inter_add_sdiff hm' hg',
      ← integral_inter_add_sdiff hm' hh',add_add_add_comm]
    exact add_le_add hleft hright
  · intro p hp
    obtain ⟨c,hp',hc⟩ := hloc p hp
    obtain ⟨L,hL,hpL,hsub⟩ := exists_compact_between isCompact_singleton c.chart.open_source
      (singleton_subset_iff.mpr hp')
    obtain ⟨A,hA,ha,he⟩ := mem_nhds_iff.mp hc
    let T := A ∩ interior L
    have ho : IsOpen T := ha.inter isOpen_interior
    have ht : p ∈ T := ⟨he,singleton_subset_iff.mp hpL⟩
    refine ⟨T,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ht),T,ho,Subset.rfl,?_⟩
    intro U hm hw hT
    exact patch_compare D D₁ D₂ hi hL hsub hm
      (fun _ h => interior_subset (hT h).2) hf hg hh (fun _ h => hA (hT h).1 (hw h))

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
