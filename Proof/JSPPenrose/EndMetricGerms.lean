import JSPPenrose.EndMetric

/-! Exact coordinate and interior formulas on neighborhoods covering the two regions. -/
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

variable {m A ε c : ℝ}
  (h : EndBand e R)
  (d : ChartRepair (e.metricInCoordinates data) (e.tensorInCoordinates data)
    m A R ε c G K v)

theorem EndBand.joined_chart (hx : R/2 < ‖x‖) :
    e.metricInCoordinates (h.joined d) x = toTensor G x ∧
    e.tensorInCoordinates (h.joined d) x = toTensor K x ∧
    pastedFactor e R v (e.chart.symm x) = v x := by
  have hp : e.chart.symm x ∈ e.outerTail (R/2) := ⟨x,hx,rfl⟩
  have ht := h.target hx
  refine ⟨?_,?_,?_⟩
  · ext i j
    change pasted e R data.metric.inner G (e.chart.symm x)
      (e.inverseDifferential x (spatialDirection i))
      (e.inverseDifferential x (spatialDirection j)) = _
    rw [pasted,ite_eq_left hp]
    exact (form_inverseDifferential e.toSmoothCoordinateChart (toTensor G) ht
      (spatialDirection i) (spatialDirection j)).trans (matrixForm_direction _ _ _)
  · ext i j
    change pasted e R data.secondFundamentalForm K (e.chart.symm x)
      (e.inverseDifferential x (spatialDirection i))
      (e.inverseDifferential x (spatialDirection j)) = _
    rw [pasted,ite_eq_left hp]
    exact (form_inverseDifferential e.toSmoothCoordinateChart (toTensor K) ht
      (spatialDirection i) (spatialDirection j)).trans (matrixForm_direction _ _ _)
  · rw [pastedFactor,ite_eq_left hp,e.chart.right_inv ht]

theorem EndBand.joined_germ (hx : R/2 < ‖x‖) :
    e.metricInCoordinates (h.joined d) =ᶠ[𝓝 x] toTensor G ∧
    e.tensorInCoordinates (h.joined d) =ᶠ[𝓝 x] toTensor K ∧
    pastedFactor e R v ∘ e.chart.symm =ᶠ[𝓝 x] v := by
  have hh := continuousAt_id.norm.eventually (lt_mem_nhds hx)
  exact ⟨hh.mono fun _ hy => (h.joined_chart d hy).1,
    hh.mono fun _ hy => (h.joined_chart d hy).2.1,
    hh.mono fun _ hy => (h.joined_chart d hy).2.2⟩

theorem EndBand.joined_core (hp : p ∈ interior (e.outerTail (3*R/4))ᶜ) :
    (h.joined d).metric.inner p = data.metric.inner p ∧
    (h.joined d).secondFundamentalForm p = data.secondFundamentalForm p ∧
    pastedFactor e R v p = v 0 :=
  ⟨h.same (fun _ => transported_metric e.toSmoothCoordinateChart data)
    (fun z hl hu => (d.inner z hl hu).1) hp,
   h.same (fun _ => transported_tensor e.toSmoothCoordinateChart data)
    (fun z hl hu => (d.inner z hl hu).2) hp,
   h.factor_constant d.constant hp⟩

end JSPPenrose.RestCorrection
