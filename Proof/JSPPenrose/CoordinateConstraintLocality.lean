module

public import JSPPenrose.BoundaryCoordinateOperator

/-!
The coordinate constraint densities depend only on the metric and tensor
germs at the point where they are evaluated.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter
open scoped Topology

theorem coordinateChristoffel_eventuallyEq {first second : TensorField} {point : SpatialPoint}
    (hequal : first =ᶠ[𝓝 point] second) (a i j : SpatialIndex) :
    (fun other => coordinateChristoffel first other a i j) =ᶠ[𝓝 point]
      (fun other => coordinateChristoffel second other a i j) := by
  filter_upwards [hequal.eventuallyEq_nhds] with other hother
  exact coordinateChristoffel_congr hother a i j

theorem coordinateRicci_congr {first second : TensorField} {point : SpatialPoint}
    (hequal : first =ᶠ[𝓝 point] second) (i j : SpatialIndex) :
    coordinateRicci first point i j = coordinateRicci second point i j := by
  have hpartial (direction a b c : SpatialIndex) :
      partialDerivative direction (fun other => coordinateChristoffel first other a b c) point =
        partialDerivative direction (fun other => coordinateChristoffel second other a b c) point :=
    partialDerivative_congr (coordinateChristoffel_eventuallyEq hequal a b c) direction
  simp only [coordinateRicci, hpartial, coordinateChristoffel_congr hequal]

theorem coordinateScalarCurvature_congr {first second : TensorField} {point : SpatialPoint}
    (hequal : first =ᶠ[𝓝 point] second) :
    coordinateScalarCurvature first point = coordinateScalarCurvature second point := by
  simp only [coordinateScalarCurvature, hequal.eq_of_nhds, coordinateRicci_congr hequal]

theorem tensorTrace_congr {firstMetric secondMetric firstTensor secondTensor : TensorField}
    {point : SpatialPoint} (hmetric : firstMetric point = secondMetric point)
    (htensor : firstTensor point = secondTensor point) :
    tensorTrace firstMetric firstTensor point = tensorTrace secondMetric secondTensor point := by
  simp only [tensorTrace, hmetric, htensor]

theorem tensorTrace_eventuallyEq {firstMetric secondMetric firstTensor secondTensor : TensorField}
    {point : SpatialPoint} (hmetric : firstMetric =ᶠ[𝓝 point] secondMetric)
    (htensor : firstTensor =ᶠ[𝓝 point] secondTensor) :
    tensorTrace firstMetric firstTensor =ᶠ[𝓝 point] tensorTrace secondMetric secondTensor := by
  filter_upwards [hmetric, htensor] with other hmetric htensor
  exact tensorTrace_congr hmetric htensor

theorem tensorNormSq_congr {firstMetric secondMetric firstTensor secondTensor : TensorField}
    {point : SpatialPoint} (hmetric : firstMetric point = secondMetric point)
    (htensor : firstTensor point = secondTensor point) :
    tensorNormSq firstMetric firstTensor point = tensorNormSq secondMetric secondTensor point := by
  simp only [tensorNormSq, hmetric, htensor]

theorem tensorDivergence_congr {firstMetric secondMetric firstTensor secondTensor : TensorField}
    {point : SpatialPoint} (hmetric : firstMetric =ᶠ[𝓝 point] secondMetric)
    (htensor : firstTensor =ᶠ[𝓝 point] secondTensor) (i : SpatialIndex) :
    tensorDivergence firstMetric firstTensor point i =
      tensorDivergence secondMetric secondTensor point i := by
  have hpartial (direction row column : SpatialIndex) :
      partialDerivative direction (fun other => firstTensor other row column) point =
        partialDerivative direction (fun other => secondTensor other row column) point := by
    apply partialDerivative_congr _ direction
    filter_upwards [htensor] with other hother
    exact congrArg (fun matrix => matrix row column) hother
  simp only [tensorDivergence, hmetric.eq_of_nhds, htensor.eq_of_nhds, hpartial,
    coordinateChristoffel_congr hmetric]

theorem energyDensity_congr {firstMetric secondMetric firstTensor secondTensor : TensorField}
    {point : SpatialPoint} (hmetric : firstMetric =ᶠ[𝓝 point] secondMetric)
    (htensor : firstTensor =ᶠ[𝓝 point] secondTensor) :
    energyDensity firstMetric firstTensor point = energyDensity secondMetric secondTensor point := by
  rw [energyDensity, energyDensity, coordinateScalarCurvature_congr hmetric,
    tensorTrace_congr hmetric.eq_of_nhds htensor.eq_of_nhds,
    tensorNormSq_congr hmetric.eq_of_nhds htensor.eq_of_nhds]

theorem momentumDensity_congr {firstMetric secondMetric firstTensor secondTensor : TensorField}
    {point : SpatialPoint} (hmetric : firstMetric =ᶠ[𝓝 point] secondMetric)
    (htensor : firstTensor =ᶠ[𝓝 point] secondTensor) (i : SpatialIndex) :
    momentumDensity firstMetric firstTensor point i =
      momentumDensity secondMetric secondTensor point i := by
  rw [momentumDensity, momentumDensity, tensorDivergence_congr hmetric htensor,
    partialDerivative_congr (tensorTrace_eventuallyEq hmetric htensor)]

theorem momentumNormSq_congr {firstMetric secondMetric firstTensor secondTensor : TensorField}
    {point : SpatialPoint} (hmetric : firstMetric =ᶠ[𝓝 point] secondMetric)
    (htensor : firstTensor =ᶠ[𝓝 point] secondTensor) :
    momentumNormSq firstMetric firstTensor point = momentumNormSq secondMetric secondTensor point := by
  simp only [momentumNormSq, hmetric.eq_of_nhds, momentumDensity_congr hmetric htensor]

theorem dominantEnergyAt_congr {firstMetric secondMetric firstTensor secondTensor : TensorField}
    {point : SpatialPoint} (hmetric : firstMetric =ᶠ[𝓝 point] secondMetric)
    (htensor : firstTensor =ᶠ[𝓝 point] secondTensor) :
    dominantEnergyAt firstMetric firstTensor point ↔ dominantEnergyAt secondMetric secondTensor point := by
  rw [dominantEnergyAt, dominantEnergyAt, momentumNormSq_congr hmetric htensor,
    energyDensity_congr hmetric htensor]

end

end JSPPenrose
