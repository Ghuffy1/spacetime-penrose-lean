import JSPPenrose.SpatialAffineFrame

/-! Cut off the coordinate directions while preserving their exact values near a compact patch. -/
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


def LocalFrame (c : SmoothCoordinateChart M) (K U : Set M) (d : Index → M → ℝ) : Prop :=
  (∀ i, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (d i)) ∧
    (∀ p ∉ U, ∀ i, d i p = 0) ∧ ∀ p ∈ K, ∀ᶠ z in 𝓝 p, ∀ i, d i z = frame c i z

theorem local_frame (hc : IsCompact K) (ho : IsOpen U)
    (hi : K ⊆ U ∩ c.chart.source) : ∃ d, LocalFrame c K U d := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨L,hL,hk,hs⟩ := exists_compact_between hc (ho.inter c.chart.open_source) hi
  obtain ⟨ρ,hρ,hz,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡∂ 3) hc.isClosed hk (n := (⊤ : ℕ∞))
  let d : Index → M → ℝ := fun i p => ρ p * frame c i p
  have hzero (p : M) (hp : p ∉ L) (i : Index) : d i p = 0 := by simp [d,hz _ hp]
  refine ⟨d,?_,fun p hp => hzero _ fun hl => hp (hs hl).1,?_⟩
  · intro i
    have ht : tsupport (d i) ⊆ L := hL.isClosed.closure_subset_iff.mpr
      (fun p hp => Classical.byContradiction fun hn => hp (hzero p hn i))
    apply contMDiff_of_tsupport
    intro p hp
    exact ρ.property.contMDiffAt.mul
      ((frame_smooth c i).contMDiffAt (c.chart.open_source.mem_nhds (hs (ht hp)).2))
  intro p hp
  filter_upwards [hρ.filter_mono (nhds_le_nhdsSet hp)] with z hz i
  simp [d,hz]

end SmoothWindow

end JSPPenrose.FixedProfileJet.ExhaustionData
