import JSPPenrose.BrayHalfChartBand
import JSPPenrose.CoordinateInitialData

/-! Smooth extension of the convex end interpolation as a metric on the whole manifold. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfEndBlendMeas : MeasurableSpace M := borel M
local instance BrayHalfEndBlendBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}

namespace Interpolation
open CoordinateInitialData


/-- Pointwise form of the coordinate metric construction, with no global chart assumption. -/
theorem form_smooth_at (chart : SmoothCoordinateChart M) (tensor : TensorField)
    (htensor : ContDiffOn ℝ ∞ tensor chart.chart.target) (center : M)
    (hcenter : center ∈ chart.chart.source) :
    ContMDiffAt I₃ ((I₃).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) ∞
      (fun point => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
        point (form chart tensor point)) center := by
  have hchart := chart.chart_smooth.contMDiffAt (chart.chart.open_source.mem_nhds hcenter)
  have htensorAt := htensor.contDiffAt
    (chart.chart.open_target.mem_nhds (chart.chart.map_source hcenter))
  have hmatrix := matrixForm_contDiff.comp_contMDiffAt
    (htensorAt.comp_contMDiffAt hchart)
  have hdifferential := hchart.mfderiv_const (m := ∞) (by simp)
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


def weight (c : SmoothCoordinateChart M) (R : ℝ) :=
  extendEnd c 1 (zoom blend R)

def interpolated (D : SmoothInitialData M) (c : SmoothCoordinateChart M) (R : ℝ) :
    IntrinsicTensorField M := fun p =>
  weight c R p • D.metric.inner p +
    (1-weight c R p) • form c (fun _ => 1) p

theorem weight_bounded (c : SmoothCoordinateChart M) (R : ℝ) (p : M) :
    weight c R p ∈ Icc (0:ℝ) 1 := by
  by_cases hp : p ∈ c.chart.source
  · rw [weight,(extendEnd_source c 1 (zoom blend R) hp).eq_of_nhds]
    exact ⟨blend.nonneg,blend.le_one⟩
  simp [weight,extendEnd,hp]

theorem weight_one (hR : 0 < R) (hp : p ∉ chartOuterTail c (R*(5/8))) :
    weight c R p = 1 := by
  by_cases hs : p ∈ c.chart.source
  · rw [weight,(extendEnd_source c 1 (zoom blend R) hs).eq_of_nhds]
    exact zoom_one blend hR (le_of_not_gt fun h => hp ⟨hs,h⟩)
  simp [weight,extendEnd,hs]

theorem weight_smooth (he : Tail U c a) (ha : a ≤ R/2) :
    ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ (weight c R) := by
  have hR : 0 < R := by linarith only [he.positive,ha]
  exact extendEnd_smooth c 1 _ (smooth_zoom blend.contDiff R) he.proper
    (fun _ hx => zoom_one blend hR (show _ ≤ R*(5/8) by linarith))

theorem inner_value (D : SmoothInitialData M) (hR : 0 < R)
    (hp : p ∉ chartOuterTail c (R*(5/8))) :
    interpolated D c R p = D.metric.inner p := by
  ext v w
  simp only [interpolated,weight_one hR hp,sub_self,add_apply,
    smul_apply,smul_eq_mul,zero_mul,one_mul,add_zero]

theorem smooth (D : SmoothInitialData M) (he : Tail U c a) (ha : a ≤ R/2) :
    ContMDiff I₃ ((I₃).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) ∞
      (fun p => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
        p (interpolated D c R p)) := by
  intro p
  have hR : 0 < R := by linarith only [he.positive,ha]
  by_cases hs : p ∈ c.chart.source
  · have hw := (weight_smooth he ha).contMDiffAt (x:=p)
    have hf := form_smooth_at c (fun _ => 1) contDiffOn_const p hs
    exact (hw.smul_section D.metric.contMDiff.contMDiffAt).add_section
      ((contMDiffAt_const.sub hw).smul_section hf)
  apply D.metric.contMDiff.contMDiffAt.congr_of_eventuallyEq
  have h := (he.mono (by linarith : a ≤ R*(5/8))).proper p hs
  filter_upwards [h] with y hy
  exact congrArg (TotalSpace.mk' _ y) (inner_value D hR hy)

end Interpolation
end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
