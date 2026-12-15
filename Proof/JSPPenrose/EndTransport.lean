import JSPPenrose.CoordinateInitialData
import JSPPenrose.PositiveFamily

/-! Pointwise transport of coordinate fields on an open chart into the bilinear form bundle. -/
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

theorem transported_smooth (chart : SmoothCoordinateChart M) (tensor : TensorField)
    (htensor : ContDiffOn ℝ (⊤:ℕ∞) tensor chart.chart.target)
    {center : M} (hcenter : center ∈ chart.chart.source) :
    ContMDiffAt (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) (⊤:ℕ∞)
      (fun point => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        point (form chart tensor point)) center := by
  have hchart := chart.chart_smooth.contMDiffAt (chart.chart.open_source.mem_nhds hcenter)
  have htensorAt := htensor.contDiffAt
    (chart.chart.open_target.mem_nhds (chart.chart.map_source hcenter))
  have hmatrix := matrixForm_contDiff.comp_contMDiffAt
    (htensorAt.comp_contMDiffAt hchart)
  have hdifferential := hchart.mfderiv_const (m := (⊤:ℕ∞)) (by simp)
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_bilinear_of_evaluations
  intro first second
  have hevaluation := (hmatrix.clm_apply
    (hdifferential.clm_apply (contMDiffAt_const (c := first)))).clm_apply
      (hdifferential.clm_apply (contMDiffAt_const (c := second)))
  apply hevaluation.congr_of_eventuallyEq
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) center
  have htrivialization : center ∈ trivialization.baseSet := mem_baseSet_trivializationAt _ _ _
  filter_upwards [trivialization.open_baseSet.mem_nhds htrivialization] with point hpoint
  have hdifferentialValue (vector : SpatialPoint) :
      inTangentCoordinates (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) id chart.chart
          (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart) center point vector =
        mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart point
          (trivialization.symm point vector) := by
    simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      TangentBundle.continuousLinearMapAt_model_space, ContinuousLinearMap.comp_apply, id_eq]
    change (1 : SpatialPoint →L[ℝ] SpatialPoint)
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart point
        (trivialization.symmL ℝ point vector)) = _
    simp only [ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      trivialization.symmL_apply hpoint]
  rw [_root_.inCoordinates_apply_eq₂ hpoint hpoint (by simp)]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply,
    form, ContinuousLinearMap.bilinearComp_apply, hdifferentialValue, Function.comp_apply]
  rfl

theorem transported_metric (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hp : p ∈ chart.chart.source) :
    form chart (chart.metricInCoordinates data) p = data.metric.inner p := by
  obtain ⟨z,hz,rfl⟩ : ∃ z ∈ chart.chart.target, chart.chart.symm z = p :=
    ⟨chart.chart p,chart.chart.map_source hp,chart.chart.left_inv hp⟩
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  let b := chart.coordinateBasis hz
  rw [← b.sum_repr v,← b.sum_repr w]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [b,chart.coordinateBasis_apply,form_inverseDifferential _ _ hz,matrixForm_direction]
  rfl

theorem transported_tensor (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hp : p ∈ chart.chart.source) :
    form chart (chart.tensorInCoordinates data) p = data.secondFundamentalForm p := by
  obtain ⟨z,hz,rfl⟩ : ∃ z ∈ chart.chart.target, chart.chart.symm z = p :=
    ⟨chart.chart p,chart.chart.map_source hp,chart.chart.left_inv hp⟩
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  let b := chart.coordinateBasis hz
  rw [← b.sum_repr v,← b.sum_repr w]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [b,chart.coordinateBasis_apply,form_inverseDifferential _ _ hz,matrixForm_direction]
  rfl

end JSPPenrose.RestCorrection
