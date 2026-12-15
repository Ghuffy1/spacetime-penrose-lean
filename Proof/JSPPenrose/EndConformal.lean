import JSPPenrose.EndMetricGerms
import JSPPenrose.RepairedConstraints
import JSPPenrose.ConformalEnergyMargin

/-! The conformally repaired manifold, its exact asymptotic model and two metric comparisons. -/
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

theorem factor_bounds (hv : ∀ z, 1 ≤ v z ∧ v z ≤ 2) (e : AsymptoticEnd M) (R : ℝ) (p : M) :
    1 ≤ pastedFactor e R v p ∧ pastedFactor e R v p ≤ 2 := by
  unfold pastedFactor
  split <;> exact hv _

theorem factor_pos (hv : ∀ z, 1 ≤ v z ∧ v z ≤ 2) (e : AsymptoticEnd M) (R : ℝ) (p : M) :
    0 < pastedFactor e R v p := zero_lt_one.trans_le (factor_bounds hv e R p).1

def EndBand.repaired (h : EndBand e R)
    (d : ChartRepair (e.metricInCoordinates data) (e.tensorInCoordinates data)
      m A R ε c G K v) : SmoothInitialData M :=
  (h.joined d).conformal (pastedFactor e R v) (h.factor_smooth d.constant d.smooth)
    (factor_pos d.bounds e R)

theorem EndBand.repaired_model (hm : 0 < m) (he : 0 < ε) :
    RepairedTail (e.metricInCoordinates (h.repaired d))
      (e.tensorInCoordinates (h.repaired d)) m R ε := by
  refine ⟨h.pos,hm,he,max (R/2) (A*R),fun z hz => ?_⟩
  obtain ⟨ht,hs⟩ := max_lt_iff.mp hz
  obtain ⟨hg,hk,hv⟩ := h.joined_chart d ht
  obtain ⟨hg',hk'⟩ := d.outer z hs.le
  rw [repaired,conformal_metricInCoordinates,conformal_tensorInCoordinates,
    hg,hk,hv,hg',hk',d.tail z hs.le,smul_zero]
  exact ⟨rfl,rfl⟩

theorem EndBand.repaired_ge (p : M) (y : SpatialTangent p) :
    (h.joined d).metric.inner p y y ≤ (h.repaired d).metric.inner p y y := by
  rw [repaired,SmoothInitialData.conformal_metric_inner]
  exact le_mul_of_one_le_left ((h.joined d).metric_nonneg _ _)
    (one_le_pow₀ (factor_bounds d.bounds e R p).1)

theorem EndBand.repaired_lower (hc : c ≤ 1) (p : M) (y : SpatialTangent p) :
    c * data.metric.inner p y y ≤ (h.repaired d).metric.inner p y y :=
  (h.joined_lower d hc p y).trans (h.repaired_ge d p y)

theorem EndBand.repaired_core (hp : p ∉ e.outerTail (R/2)) (y : SpatialTangent p) :
    data.metric.inner p y y ≤ (h.repaired d).metric.inner p y y := by
  rw [← (h.joined_core d (h.inside hp)).1]
  exact h.repaired_ge d _ _

end JSPPenrose.RestCorrection
