import JSPPenrose.TerminalChartIsometry

/-! The stretched collar preserves the strict budget, regularity of level tests and ordering of the time slices. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}


open FiberBundle RestCorrection
variable {ψ : M → ℝ} (hψ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ ψ)
set_option maxHeartbeats 450000


variable {m β a₀ : ℝ} {a : M → ℝ} {σ : HorizonSign}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f)
    (ha : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ a)

open ProductCollar
variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
    {C u : ℝ}

variable {Z : TerminalChart data S}

namespace TerminalChart.Fits
variable (h : Z.Fits C f a)
include h

theorem slack (hp : p ∈ Z.chart.source) (hi : (𝓡∂ 3).IsInteriorPoint p)
    (hm : 0 < m) (hg : m ≤ constraintMargin data p)
    (hbig : 4 ≤ m*a p) (hβ : β ∈ Icc (0:ℝ) 1) (ha₀ : a₀ ∈ Icc (0:ℝ) (m/4)) :
    TraceSlack (taperedData data σ β hf ha) a₀ p := by
  apply TraceSlack.transfer _ (taperedData.pure hf ha
    ((Z.chart.open_source.eventually_mem hp).mono (fun _ hu => Z.field _ hu)))
  apply timeWarp.slack hf ha hm _ hbig hβ _ ha₀
  · rw [h.margin hf ha hp hi]
    exact hg
  · rw [h.window _ hp]
    exact terminalWindow.bounds _

theorem transferred_test {g : M → ℝ}
    (hp : p ∈ Z.chart.source) (hi : (𝓡∂ 3).IsInteriorPoint p)
    (hg : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 g p)
    (hr : mvfderiv (I:=𝓡∂ 3) g p ≠ 0)
    (ht : ∀ᶠ z in 𝓝 p, g z = -(Z.chart z).2) (σ : HorizonSign) (β : ℝ) :
    ∃ G : M → ℝ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 G p ∧
      mvfderiv (I:=𝓡∂ 3) G p ≠ 0 ∧
      lev (taperedData data σ β hf ha) σ G p = lev data σ g p - β*f p ∧
      ∀ᶠ z in 𝓝 p, (g z ≤ g p ↔ G z ≤ G p) ∧ (g p ≤ g z ↔ G p ≤ G z) := by
  let u := (Z.chart p).2
  let L := Z.move C u
  obtain ⟨hm,he⟩ := Z.around hp C
  have hm' : p ∈ L.source := hm
  have he' : L p = p := he
  have hs := (Z.move_smooth C u).contMDiffAt (L.open_source.mem_nhds hm')
  have hg' : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 g (L p) := by rw [he']; exact hg
  have hG : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 (g ∘ L) p :=
    hg'.comp p (hs.of_le (by simp))
  have hic := mem_interiorSmoothCoordinateChart_source hi
  have hl := (h.patch hf ha u).level (f:=g) (g₀:=g ∘ L) σ.factor hm' hic hg' hG .rfl
  change signedLevel data σ.factor g (L p) = _ ∧ (mvfderiv (I:=𝓡∂ 3) g (L p) ≠ 0 ↔ _) at hl
  rw [he'] at hl
  have hr' := hl.2.mp hr
  refine ⟨g ∘ L,hG,hr',?_,?_⟩
  · have hs' := taperedData.pure (σ:=σ) (β:=β) (data:=data) hf ha
      ((Z.chart.open_source.eventually_mem hp).mono (fun _ hu => Z.field _ hu))
    exact (signedLevel_local σ.factor hic hG hs').trans
      ((timeWarp.level hf ha σ β hr').trans (congrArg (· - β*f p) hl.1.symm))
  have hz : Tendsto L (𝓝 p) (𝓝 p) := by
    have hL : Tendsto L (𝓝 p) (𝓝 (L p)) := hs.continuousAt
    rwa [he'] at hL
  filter_upwards [ht,hz.eventually ht,L.open_source.eventually_mem hm'] with z h₁ h₂ h₃
  have hmz : Z.chart (L z) = retime S C u (Z.chart z) := Z.chart_move h₃
  simp only [Function.comp_apply,he',h₁,h₂,hmz,retime.value,ht.self_of_nhds]
  have hx := stretchTime.monotone_strict C u
  have hu : stretchTime C u (Z.chart p).2 = (Z.chart p).2 := stretchTime.fixed C u
  rw [neg_le_neg_iff, neg_le_neg_iff, neg_le_neg_iff, neg_le_neg_iff]
  exact ⟨by simpa only [hu] using (hx.le_iff_le (a:=(Z.chart p).2) (b:=(Z.chart z).2)).symm,
    by simpa only [hu] using (hx.le_iff_le (a:=(Z.chart z).2) (b:=(Z.chart p).2)).symm⟩

end TerminalChart.Fits

end JSPPenrose.FixedProfileJet.ExhaustionData
