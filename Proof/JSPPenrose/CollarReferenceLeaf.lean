import JSPPenrose.CollarLeafRestriction
import JSPPenrose.CollarConformalLeaf

/-!
A reference leaf metric pulled back by the actual tangential projection
is time independent. The prescribed conformal evolution follows from f_t.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Filter Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

def referenceLeaf (metric : SurfaceCalculus.MetricField) : LeafMetricField :=
  metric ∘ BoundaryModel.projection

theorem referenceLeaf_restriction (metric : SurfaceCalculus.MetricField) (time : ℝ) :
    leafRestriction time (referenceLeaf metric) = metric := by
  funext point
  have hprojection : BoundaryModel.projection (leafInclusion time point) = point := by
    ext index
    exact leafInclusion_succ time point index
  change metric (BoundaryModel.projection (leafInclusion time point)) = metric point
  rw [hprojection]

theorem referenceLeaf_contDiffAt {metric : SurfaceCalculus.MetricField} {point : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric (BoundaryModel.projection point)) :
    ContDiffAt ℝ ∞ (referenceLeaf metric) point :=
  hmetric.comp point BoundaryModel.projection.contDiff.contDiffAt

theorem referenceLeaf_timeDerivative {metric : SurfaceCalculus.MetricField} {point : SpatialPoint}
    (hmetric : DifferentiableAt ℝ metric (BoundaryModel.projection point)) :
    leafPartial 0 (referenceLeaf metric) point = 0 := by
  have hprojection : BoundaryModel.projection (spatialDirection 0) = 0 := by
    ext index
    simp [BoundaryModel.projection_apply, spatialDirection]
  have hcomposition := hmetric.hasFDerivAt.comp point BoundaryModel.projection.hasFDerivAt
  ext row column
  have hentry := (SurfaceCalculus.entryMap row column).hasFDerivAt.comp point hcomposition
  change HasFDerivAt (fun other => referenceLeaf metric other row column)
    ((SurfaceCalculus.entryMap row column).comp
      ((fderiv ℝ metric (BoundaryModel.projection point)).comp BoundaryModel.projection)) point at hentry
  change partialDerivative 0 (fun other => referenceLeaf metric other row column) point = 0
  unfold partialDerivative
  rw [hentry.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hprojection,
    map_zero, map_zero]

theorem referenceLeaf_conformal_evolution
    {metric : SurfaceCalculus.MetricField} {lapse coefficient factor : SpatialPoint → ℝ}
    {point : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric (BoundaryModel.projection point))
    (hfactor : ContDiffAt ℝ ∞ factor point)
    (hevolution : ∀ᶠ other in 𝓝 point, partialDerivative 0 factor other = -lapse other * coefficient other) :
    ∀ᶠ other in 𝓝 point, leafPartial 0 (conformalLeaf (referenceLeaf metric) factor) other =
      (-2 * lapse other * coefficient other) • conformalLeaf (referenceLeaf metric) factor other := by
  have hreference := referenceLeaf_contDiffAt hmetric
  have hreferenceNear : ∀ᶠ other in 𝓝 point, DifferentiableAt ℝ (referenceLeaf metric) other :=
    ((hreference.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
      fun _ h => h.differentiableAt (by simp)
  have hmetricNear : ∀ᶠ other in 𝓝 point, DifferentiableAt ℝ metric (BoundaryModel.projection other) :=
    BoundaryModel.projection.continuous.continuousAt.eventually
      (((hmetric.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
        fun _ h => h.differentiableAt (by simp))
  have hfactorNear : ∀ᶠ other in 𝓝 point, DifferentiableAt ℝ factor other :=
    ((hfactor.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
      fun _ h => h.differentiableAt (by simp)
  filter_upwards [hreferenceNear, hmetricNear, hfactorNear, hevolution] with other hreference hmetric hfactor hevolution
  exact conformalLeaf_timeDerivative hreference hfactor (referenceLeaf_timeDerivative hmetric) hevolution

end

end JSPPenrose.CollarCoordinates
