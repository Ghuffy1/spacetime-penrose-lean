import JSPPenrose.RadialTerms
import JSPPenrose.ConformalEnergyMargin

/-! The coordinate source equals the intrinsic Laplacian plus the covector norm in the conformal estimate. -/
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

theorem gradient_entry (e : AsymptoticEnd M) (data : SmoothInitialData M)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) u)
    (hx : x ∈ e.chart.target) (i : I) :
    data.secondFundamentalForm (e.chart.symm x) (data.gradient u (e.chart.symm x))
      (e.coordinateBasis hx i) =
      formGradient (e.metricInCoordinates data) (e.tensorInCoordinates data) (u ∘ e.chart.symm) x i := by
  rw [e.gradient_eq_coordinates data u hu hx,map_sum,sum_apply,formGradient]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul,smul_apply,smul_eq_mul,e.coordinateVector_eq_basis a hx,e.coordinateBasis_apply,e.coordinateBasis_apply]
  rfl

theorem chart_source (e : AsymptoticEnd M) (data : SmoothInitialData M)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) u) (hx : x ∈ e.chart.target) :
    data.laplacian u (e.chart.symm x) +
      data.covectorNorm (e.chart.symm x)
        (data.secondFundamentalForm (e.chart.symm x) (data.gradient u (e.chart.symm x))) =
      coordinateSource (e.metricInCoordinates data) (e.tensorInCoordinates data)
        (u ∘ e.chart.symm) x := by
  rw [coordinateSource,e.laplacian_eq_coordinates data u hu hx]
  congr 1
  let v := data.secondFundamentalForm (e.chart.symm x) (data.gradient u (e.chart.symm x))
  have hg : data.metricInBasis (e.chart.symm x) (e.coordinateBasis hx) =
      e.metricInCoordinates data x := e.gram_coordinateBasis data hx
  rw [← Real.sqrt_sq (data.covectorNorm_nonneg (e.chart.symm x) v),
    data.covectorNorm_sq_eq_basis _ _ (e.coordinateBasis hx),hg]
  simp only [v,gradient_entry e data hu hx,formCost]

end JSPPenrose.RestCorrection
