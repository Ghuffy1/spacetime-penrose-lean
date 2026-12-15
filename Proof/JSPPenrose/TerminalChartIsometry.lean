import JSPPenrose.TerminalChart

/-! Reparametrizing a product collar absorbs the rank-one stretch and preserves its time-symmetric constraint margin. -/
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

structure TerminalChart.Fits (Z : TerminalChart data S) (C : ℝ) (f a : M → ℝ) : Prop where
  window : ∀ p ∈ Z.chart.source, f p = terminalWindow (Z.chart p).2
  weight : ∀ p ∈ Z.chart.source, a p = C * Z.lapse (Z.chart p).1

namespace TerminalChart.Fits
variable (h : Z.Fits C f a)
include h

theorem window_derivative (hp : p ∈ Z.chart.source) (v : SpatialTangent p) :
    mvfderiv (I:=𝓡∂ 3) f p v =
      deriv terminalWindow (Z.chart p).2 * (mfderiv (𝓡∂ 3) model Z.chart p v).2 := by
  have he : f =ᶠ[𝓝 p] (terminalWindow ∘ Prod.snd) ∘ Z.chart :=
    (Z.chart.open_source.eventually_mem hp).mono (fun _ hz => h.window _ hz)
  have hd : mvfderiv (I:=𝓡∂ 3) f p =
      mvfderiv (I:=𝓡∂ 3) ((terminalWindow ∘ Prod.snd) ∘ Z.chart) p := by
    unfold mvfderiv
    rw [he.mfderiv_eq]
    rfl
  have hf' : ContMDiff model 𝓘(ℝ,ℝ) ∞ (terminalWindow ∘ (Prod.snd : S × ℝ → ℝ)) :=
    terminalWindow.smooth.contMDiff.comp contMDiff_snd
  rw [hd,mvfderiv_comp_apply p (hf'.mdifferentiableAt (by simp))
    ((Z.forward.contMDiffAt (Z.chart.open_source.mem_nhds hp)).mdifferentiableAt (by simp))]
  exact time_on_product _ ((terminalWindow.smooth.differentiable
    (by simp) _).hasDerivAt) _

theorem form (hp : p ∈ (Z.move C u).source) (v w : SpatialTangent p) :
    data.metric.inner (Z.move C u p)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Z.move C u) p v)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Z.move C u) p w) =
        warpedInner data f a p v w := by
  have h₀ := Z.in_chart hp
  rw [Z.form _ (Z.moved hp),warpedInner_apply,Z.form p h₀,
    h.weight _ h₀,h.window_derivative h₀,h.window_derivative h₀]
  have hv := Z.move_vector hp v
  have hw := Z.move_vector hp w
  rw [hv,hw,Z.chart_move hp,retime.value]
  simp only
  suffices ∀ L x y A d C : ℝ, A^2 = 1+(C*d)^2 →
      L^2*(A*x)*(A*y) = L^2*x*y + (C*L)^2*(d*x*(d*y)) by
    rw [this _ _ _ _ _ _ (stretchSpeed.sq C (Z.chart p).2)]
    ring
  intro L x y A d c hc
  linear_combination L^2*x*y*hc

def patch (h : Z.Fits C f a) (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f)
    (ha : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ a) (u : ℝ) :
    CommonPatch data (warpedData data f a hf ha) where
  map := (Z.move C u).symm
  smooth := Z.move_back C u
  back := Z.move_smooth C u
  metric p hp := h.form (u:=u) hp
  tensor p hp v w := by
    change data.secondFundamentalForm (Z.move C u p) _ _ = _
    rw [Z.field _ (Z.moved (u:=u) hp)]
    rfl

theorem margin (hp : p ∈ Z.chart.source) (hi : (𝓡∂ 3).IsInteriorPoint p) :
    constraintMargin (warpedData data f a hf ha) p = constraintMargin data p := by
  obtain ⟨hm,he⟩ := Z.around hp C
  have h' := (h.patch hf ha (Z.chart p).2).margin hm hi
  change constraintMargin data (Z.move C (Z.chart p).2 p) = _ at h'
  rw [he] at h'
  exact h'.symm

end TerminalChart.Fits

end JSPPenrose.FixedProfileJet.ExhaustionData
