import JSPPenrose.EndConformal
import JSPPenrose.MetricComparison

/-! The lower metric bound gives completeness. Vanishing in end coordinates gives compact support. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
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

open FixedProfileJet.ExhaustionData

variable [T2Space M]

theorem EndBand.complete (hc : 0 < c) (hc' : c ≤ 1) (hd : data.IsComplete) :
    (h.repaired d).IsComplete := by
  have hl : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have ht (z : M) (y : SpatialTangent z) :
      data.tangentNorm z y ≤ (Real.sqrt c)⁻¹ * (h.repaired d).tangentNorm z y := by
    rw [le_inv_mul_iff₀ hl]
    unfold SmoothInitialData.tangentNorm
    rw [← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt (h.repaired_lower d hc' z y)
  exact data.isComplete_of_riemannianEDist_le _ _ (inv_pos.mpr hl)
    (data.riemannianEDist_le_mul_of_tangentNorm_le _ _ (inv_pos.mpr hl) ht) hd

variable [ConnectedSpace M]

theorem RepairedTail.support
    (hd : RepairedTail (e.metricInCoordinates data) (e.tensorInCoordinates data) m R ε)
    (hc : e.compactSet.Nonempty) :
    ∃ L : Set M, IsCompact L ∧ ∀ p ∉ L, data.secondFundamentalForm p = 0 := by
  obtain ⟨s,hs⟩ := hd.exact_tail
  let r := max e.radius s
  have hr : e.radius ≤ r := le_max_left _ _
  refine ⟨(e.outerTail r)ᶜ,e.isCompact_compl_outerTail data hd.end_decay hc hr,?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := show y ∈ e.outerTail r from not_not.mp hy
  have ht : z ∈ e.chart.target := by
    rw [e.chart_target]
    exact hr.trans_lt hz
  have hk := (hs z ((le_max_right _ _).trans_lt hz)).2
  rw [← transported_tensor e.toSmoothCoordinateChart data (e.chart.map_target ht)]
  have he : e.toSmoothCoordinateChart.tensorInCoordinates data
      (e.toSmoothCoordinateChart.chart (e.chart.symm z)) = 0 := by
    change e.tensorInCoordinates data (e.chart (e.chart.symm z)) = 0
    rw [e.chart.right_inv ht,hk]
  unfold CoordinateInitialData.form
  rw [he]
  have hf : matrixForm 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    apply ContinuousLinearMap.ext
    intro t
    simp [matrixForm_apply]
  rw [hf]
  rfl

end JSPPenrose.RestCorrection
