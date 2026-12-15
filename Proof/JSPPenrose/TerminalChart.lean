import JSPPenrose.StretchProductMap

/-! A product description on an arbitrary open subset. Conjugation of the clock change through this description fixes the chosen point. -/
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

structure TerminalChart (data : SmoothInitialData M) (S : Type*) [TopologicalSpace S]
    [ChartedSpace SurfacePoint S] where
  chart : OpenPartialHomeomorph M (S × ℝ)
  forward : ContMDiffOn (𝓡∂ 3) model ∞ chart chart.source
  inverse : ContMDiffOn model (𝓡∂ 3) ∞ chart.symm chart.target
  lapse : S → ℝ
  horizontal : S → SurfacePoint → SurfacePoint → ℝ
  field : ∀ p ∈ chart.source, data.secondFundamentalForm p = 0
  form : ∀ p ∈ chart.source, ∀ v w : SpatialTangent p,
    data.metric.inner p v w =
      lapse (chart p).1 ^ 2 * (mfderiv (𝓡∂ 3) model chart p v).2 *
        (mfderiv (𝓡∂ 3) model chart p w).2 +
      horizontal (chart p).1 (mfderiv (𝓡∂ 3) model chart p v).1 (mfderiv (𝓡∂ 3) model chart p w).1

namespace TerminalChart
variable (Z : TerminalChart data S)

def move (C u : ℝ) : OpenPartialHomeomorph M M :=
  (Z.chart.trans (retime S C u).toOpenPartialHomeomorph).trans Z.chart.symm

theorem move_smooth (C u : ℝ) :
    ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ (Z.move C u) (Z.move C u).source := by
  refine Z.inverse.comp (f:=(retime S C u) ∘ Z.chart) ?_ (fun _ h => h.2)
  exact ((retime.smooth C u).comp_contMDiffOn Z.forward).mono (fun _ h => h.1.1)

theorem move_back (C u : ℝ) :
    ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ (Z.move C u).symm (Z.move C u).target := by
  refine Z.inverse.comp (f:=(retime S C u).symm ∘ Z.chart) ?_ (fun _ h => h.2.2)
  exact ((retime.back C u).comp_contMDiffOn Z.forward).mono (fun _ h => h.1)

theorem in_chart (hp : p ∈ (Z.move C u).source) : p ∈ Z.chart.source := hp.1.1

theorem moved (hp : p ∈ (Z.move C u).source) : Z.move C u p ∈ Z.chart.source :=
  Z.chart.map_target hp.2

theorem chart_move (hp : p ∈ (Z.move C u).source) :
    Z.chart (Z.move C u p) = retime S C u (Z.chart p) :=
  Z.chart.right_inv hp.2

theorem around (hp : p ∈ Z.chart.source) (C : ℝ) :
    p ∈ (Z.move C (Z.chart p).2).source ∧ Z.move C (Z.chart p).2 p = p := by
  have he : retime S C (Z.chart p).2 (Z.chart p) = Z.chart p := by
    rw [retime.value,stretchTime.fixed]
  constructor
  · refine ⟨⟨hp,mem_univ _⟩,?_⟩
    change retime S C (Z.chart p).2 (Z.chart p) ∈ Z.chart.target
    rw [he]
    exact Z.chart.map_source hp
  change Z.chart.symm (retime S C (Z.chart p).2 (Z.chart p)) = _
  rw [he,Z.chart.left_inv hp]

theorem move_vector (hp : p ∈ (Z.move C u).source) (v : SpatialTangent p) :
    (mfderiv (𝓡∂ 3) model Z.chart (Z.move C u p)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Z.move C u) p v) : SurfacePoint × ℝ) =
        ((mfderiv (𝓡∂ 3) model Z.chart p v).1,
         stretchSpeed C (Z.chart p).2 * (mfderiv (𝓡∂ 3) model Z.chart p v).2) := by
  have hn := (Z.move C u).open_source.mem_nhds hp
  have he : Z.chart ∘ (Z.move C u) =ᶠ[𝓝 p] (retime S C u) ∘ Z.chart :=
    Eventually.mono hn (fun _ hz => Z.chart_move hz)
  have hd := he.mfderiv_eq (I:=𝓡∂ 3) (I':=model)
  rw [mfderiv_comp p ((Z.forward.contMDiffAt
    (Z.chart.open_source.mem_nhds (Z.moved hp))).mdifferentiableAt (by simp))
    (((Z.move_smooth C u).contMDiffAt hn).mdifferentiableAt (by simp)),
    mfderiv_comp p ((retime.smooth C u).mdifferentiableAt (by simp))
    ((Z.forward.contMDiffAt (Z.chart.open_source.mem_nhds (Z.in_chart hp))).mdifferentiableAt (by simp))] at hd
  exact (congrArg (fun d => d v) hd).trans (retime.derivative C u _ _)
end TerminalChart

end JSPPenrose.FixedProfileJet.ExhaustionData
