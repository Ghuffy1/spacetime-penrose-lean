import JSPPenrose.TerminalTransport

/-! Transport any controlled level test at a point. In the moving region the test is minus product time, and elsewhere the translation is locally constant. -/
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

theorem TerminalChart.Fits.level_test {g : M → ℝ} {Δ : ℝ}
    (h : Z.Fits C f a) (hp : (𝓡∂ 3).IsInteriorPoint p)
    (hg : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 g p)
    (hr : mvfderiv (I:=𝓡∂ 3) g p ≠ 0)
    (he : lev data σ g p ∈ Icc (k-Δ/4) (Δ/4))
    (hβ : 0 ≤ β)
    (ht : (f =ᶠ[𝓝 p] fun _ => 1) ∨
      (p ∈ Z.chart.source ∧ ∀ᶠ z in 𝓝 p, g z = -(Z.chart z).2)) :
    ∃ G : M → ℝ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 G p ∧
      mvfderiv (I:=𝓡∂ 3) G p ≠ 0 ∧
      lev (taperedData data σ β hf ha) σ G p ∈ Icc (k-β-Δ/4) (Δ/4) ∧
      ∀ᶠ z in 𝓝 p, (g z ≤ g p ↔ G z ≤ G p) ∧ (g p ≤ g z ↔ G p ≤ G z) := by
  rcases ht with ho|⟨hu,ht⟩
  · refine ⟨g,hg,hr,?_,Eventually.of_forall (fun _ => ⟨Iff.rfl,Iff.rfl⟩)⟩
    have h₁ : lev (taperedData data σ β hf ha) σ g p =
        lev (translateData data σ β) σ g p :=
      signedLevel_local σ.factor (mem_interiorSmoothCoordinateChart_source hp) hg
        (taperedData.one hf ha ho)
    rw [h₁,translateData.level data σ β hr]
    constructor <;> linarith only [he.1,he.2,hβ]
  obtain ⟨G,hG,hG',hv,hz⟩ := h.transferred_test hf ha hu hp hg hr ht σ β
  refine ⟨G,hG,hG',?_,hz⟩
  rw [hv,h.window p hu]
  obtain ⟨h₁,h₂⟩ := terminalWindow.bounds (Z.chart p).2
  constructor
  · linarith only [he.1,mul_le_mul_of_nonneg_left h₂ hβ]
  · exact (sub_le_self _ (mul_nonneg hβ h₁)).trans he.2

end JSPPenrose.FixedProfileJet.ExhaustionData
