import JSPPenrose.EndBand

/-! Pasting on the end with a neighborhood of exact overlap on the original side. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

open scoped Manifold
open AsymptoticEnd

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) M]
  {data : SmoothInitialData M} {e : AsymptoticEnd M}

open Bundle Manifold
variable {u : M → ℝ} {x : E}

open CoordinateInitialData
variable {p : M} {g k : TensorField}

variable {R : ℝ} {G K : Field}

variable {a : IntrinsicTensorField M} {v : E → ℝ}

open Classical in
def pasted (e : AsymptoticEnd M) (R : ℝ) (a : IntrinsicTensorField M)
    (G : Field) : IntrinsicTensorField M :=
  fun p => if p ∈ e.outerTail (R/2) then
    form e.toSmoothCoordinateChart (toTensor G) p else a p

open Classical in
def pastedFactor (e : AsymptoticEnd M) (R : ℝ) (v : E → ℝ) : M → ℝ :=
  fun p => if p ∈ e.outerTail (R/2) then v (e.chart p) else v 0

theorem EndBand.same (h : EndBand e R)
    (ha : ∀ z ∈ e.chart.source, form e.toSmoothCoordinateChart g z = a z)
    (he : ∀ x : E, R/2 < ‖x‖ → ‖x‖ ≤ R → toTensor G x = g x)
    (hp : p ∈ interior (e.outerTail (3*R/4))ᶜ) :
    pasted e R a G p = a p := by
  unfold pasted
  split
  · next ht =>
      obtain ⟨hs,hl⟩ := h.source ht
      rw [← ha p hs]
      have heq := he _ hl ((h.inner_norm hp ht).trans (by linarith [h.pos]))
      unfold form
      change toTensor G (e.toSmoothCoordinateChart.chart p) = g (e.toSmoothCoordinateChart.chart p) at heq
      rw [heq]
  · rfl

theorem EndBand.pasted_smooth (h : EndBand e R)
    (ha : ∀ z ∈ e.chart.source, form e.toSmoothCoordinateChart g z = a z)
    (he : ∀ x : E, R/2 < ‖x‖ → ‖x‖ ≤ R → toTensor G x = g x)
    (hr : Regular G)
    (hs : ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) (⊤:ℕ∞)
      (fun p => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) p (a p))) :
    ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) (⊤:ℕ∞)
      (fun p => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) p (pasted e R a G p)) := by
  intro z
  by_cases hz : z ∈ e.outerTail (R/2)
  · apply (transported_smooth e.toSmoothCoordinateChart (toTensor G) hr.tensor.contDiffOn
      (h.source hz).1).congr_of_eventuallyEq
    filter_upwards [(e.outerTail_isOpen h.far.le).mem_nhds hz] with y hy
    simp only [pasted,ite_eq_left hy]
  apply (hs z).congr_of_eventuallyEq
  filter_upwards [isOpen_interior.mem_nhds (h.inside hz)] with y hy
  rw [h.same ha he hy]

theorem EndBand.factor_constant (h : EndBand e R)
    (hc : ∀ x : E, ‖x‖ ≤ 3*R/4 → v x = v 0)
    (hp : p ∈ interior (e.outerTail (3*R/4))ᶜ) : pastedFactor e R v p = v 0 := by
  unfold pastedFactor
  split
  · next hs => exact hc _ (h.inner_norm hp hs)
  · rfl

theorem EndBand.factor_smooth (h : EndBand e R)
    (hc : ∀ x : E, ‖x‖ ≤ 3*R/4 → v x = v 0) (hs : ContDiff ℝ (⊤:ℕ∞) v) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) (⊤:ℕ∞) (pastedFactor e R v) := by
  intro z
  by_cases hz : z ∈ e.outerTail (R/2)
  · apply (hs.contDiffAt.comp_contMDiffAt
      (e.chart_smooth.contMDiffAt (e.chart.open_source.mem_nhds
        (h.source hz).1))).congr_of_eventuallyEq
    filter_upwards [(e.outerTail_isOpen h.far.le).mem_nhds hz] with y hy
    simp only [pastedFactor,ite_eq_left hy,Function.comp_apply]
  apply (contMDiffAt_const (c := v 0)).congr_of_eventuallyEq
  filter_upwards [isOpen_interior.mem_nhds (h.inside hz)] with y hy
  exact h.factor_constant hc hy

end JSPPenrose.RestCorrection
