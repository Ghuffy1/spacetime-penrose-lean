import JSPPenrose.EndPaste
import JSPPenrose.TimelikeChartRepair

/-! The repaired initial data before the final conformal change, with a uniform metric lower bound. -/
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

include h d in
theorem EndBand.pasted_pos (p : M) (y : SpatialTangent p) (hy : y ≠ 0) :
    0 < pasted e R data.metric.inner G p y y := by
  unfold pasted
  split
  · next hp =>
      obtain ⟨hs,hl⟩ := h.source hp
      simp only [form,ContinuousLinearMap.bilinearComp_apply]
      refine matrixForm_pos _ (d.positive _ hl)
        (mfderiv (𝓡∂ 3) 𝓘(ℝ,E) e.chart p y) ?_
      intro he
      apply hy
      apply (e.chart_differentiable.mfderiv hs).injective
      change mfderiv (𝓡∂ 3) 𝓘(ℝ,E) e.chart p y = mfderiv (𝓡∂ 3) 𝓘(ℝ,E) e.chart p 0
      rw [map_zero]
      exact he
  · exact data.metric.pos p y hy

theorem pasted_symm (ha : ∀ (p : M) (y z : SpatialTangent p), a p y z = a p z y)
    (hs : Symmetric G) (p : M) (y z : SpatialTangent p) :
    pasted e R a G p y z = pasted e R a G p z y := by
  unfold pasted
  split
  · simp only [form,ContinuousLinearMap.bilinearComp_apply]
    refine matrixForm_symmetric _ ?_ _ _
    ext i j
    exact congrFun (hs j i) (e.chart p)
  · exact ha p y z

theorem bounded_form (chart : SmoothCoordinateChart M) (tensor : TensorField)
    {point : M} (hpoint : point ∈ chart.chart.source)
    (hpositive : (tensor (chart.chart point)).PosDef) :
    Bornology.IsVonNBounded ℝ {vector : SpatialTangent point |
      form chart tensor point vector vector < 1} := by
  let inverse : SpatialPoint →L[ℝ] SpatialTangent point :=
    (chart.chart_differentiable.mfderiv hpoint).symm.toContinuousLinearMap
  have hbounded := (positiveForm_isVonNBounded
    (matrixForm (tensor (chart.chart point)))
    (matrixForm_pos _ hpositive)).image inverse
  apply hbounded.subset
  intro vector hvector
  refine ⟨mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart point vector, hvector, ?_⟩
  exact (chart.chart_differentiable.mfderiv hpoint).symm_apply_apply vector


include h d in
theorem EndBand.bounded (p : M) :
    Bornology.IsVonNBounded ℝ {y : SpatialTangent p |
      pasted e R data.metric.inner G p y y < 1} := by
  by_cases hp : p ∈ e.outerTail (R/2)
  · simp only [pasted,ite_eq_left hp]
    exact bounded_form e.toSmoothCoordinateChart (toTensor G) (h.source hp).1
      (d.positive _ (h.source hp).2)
  simp only [pasted,ite_eq_right hp]
  exact data.metric.isVonNBounded p

def EndBand.joined (h : EndBand e R)
    (d : ChartRepair (e.metricInCoordinates data) (e.tensorInCoordinates data)
      m A R ε c G K v) : SmoothInitialData M where
  metric := {
    inner := pasted e R data.metric.inner G
    symm := pasted_symm data.metric.symm d.symmetric.1
    pos := h.pasted_pos d
    isVonNBounded := h.bounded d
    contMDiff := h.pasted_smooth (fun _ => transported_metric e.toSmoothCoordinateChart data)
      (fun x hl hu => (d.inner x hl hu).1) d.regular.1 data.metric.contMDiff }
  secondFundamentalForm := pasted e R data.secondFundamentalForm K
  tensor_symmetric := pasted_symm data.tensor_symmetric d.symmetric.2
  tensor_smooth := h.pasted_smooth (fun _ => transported_tensor e.toSmoothCoordinateChart data)
    (fun x hl hu => (d.inner x hl hu).2) d.regular.2 data.tensor_smooth
  compact_boundary := data.compact_boundary

theorem EndBand.joined_lower (hc : c ≤ 1) (p : M) (y : SpatialTangent p) :
    c * data.metric.inner p y y ≤ (h.joined d).metric.inner p y y := by
  change _ ≤ pasted e R data.metric.inner G p y y
  unfold pasted
  split
  · next hp =>
      obtain ⟨hs,hl⟩ := h.source hp
      rw [← transported_metric e.toSmoothCoordinateChart data hs]
      simp only [form,ContinuousLinearMap.bilinearComp_apply,matrixForm_apply]
      exact d.comparison _ hl (mfderiv (𝓡∂ 3) 𝓘(ℝ,E) e.chart p y)
  · exact mul_le_of_le_one_left (data.metric_nonneg p y) hc

end JSPPenrose.RestCorrection
