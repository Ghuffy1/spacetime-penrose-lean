module

public import JSPPenrose.CoordinateContractions
public import JSPPenrose.IntrinsicRegularity
public import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
The vector fields induced by smooth Euclidean coordinates. Their smoothness,
commutation and action on scalar functions connect manifold derivatives to
the coordinate partial derivatives in the constraint equations.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Bundle FiberBundle Manifold Module
open scoped Manifold ContDiff Topology BigOperators

def constantSpatialVector (v : SpatialPoint) (x : SpatialPoint) :
    TangentSpace 𝓘(ℝ, SpatialPoint) x := v

theorem constantSpatialVector_smooth (v : SpatialPoint) :
    ContMDiff 𝓘(ℝ, SpatialPoint) 𝓘(ℝ, SpatialPoint).tangent ∞
      (fun x : SpatialPoint =>
        TotalSpace.mk' SpatialPoint (E := TangentSpace 𝓘(ℝ, SpatialPoint)) x (constantSpatialVector v x)) := by
  apply contMDiff_vectorSpace_iff_contDiff.mpr
  exact contDiff_const

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def coordinateVector (coordinateChart : SmoothCoordinateChart M) (i : SpatialIndex) : SpatialVectorField M :=
  VectorField.mpullback (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) coordinateChart.chart
    (constantSpatialVector (spatialDirection i))

theorem chartDifferential_isInvertible (coordinateChart : SmoothCoordinateChart M) {y : M}
    (hy : y ∈ coordinateChart.chart.source) :
    (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) coordinateChart.chart y).IsInvertible :=
  ⟨coordinateChart.chart_differentiable.mfderiv hy, rfl⟩

theorem coordinateVector_smoothAt (coordinateChart : SmoothCoordinateChart M) (i : SpatialIndex)
    {y : M} (hy : y ∈ coordinateChart.chart.source) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun z => TotalSpace.mk' SpatialPoint z (coordinateChart.coordinateVector i z)) y := by
  exact (constantSpatialVector_smooth (spatialDirection i) (coordinateChart.chart y)).mpullback_vectorField_preimage
    (coordinateChart.chart_smooth.contMDiffAt (coordinateChart.chart.open_source.mem_nhds hy))
    (coordinateChart.chartDifferential_isInvertible hy) (by simp)

theorem coordinateVector_in_chart (coordinateChart : SmoothCoordinateChart M) (i : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    coordinateChart.coordinateVector i (coordinateChart.chart.symm x) =
      coordinateChart.inverseDifferential x (spatialDirection i) := by
  change (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) coordinateChart.chart (coordinateChart.chart.symm x)).inverse
    (spatialDirection i) = _
  apply (coordinateChart.chartDifferential_isInvertible (coordinateChart.chart.map_target hx)).inverse_apply_eq.mpr
  exact (congrArg (fun derivative => derivative (spatialDirection i))
    (coordinateChart.chart_differentiable.comp_symm_deriv hx)).symm

theorem coordinateVector_eq_basis (coordinateChart : SmoothCoordinateChart M) (i : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    coordinateChart.coordinateVector i (coordinateChart.chart.symm x) = coordinateChart.coordinateBasis hx i := by
  rw [coordinateVector_in_chart coordinateChart i hx, coordinateBasis_apply]

theorem coordinateVector_commute (coordinateChart : SmoothCoordinateChart M) (i j : SpatialIndex)
    {y : M} (hy : y ∈ coordinateChart.chart.source) :
    VectorField.mlieBracket (𝓡∂ 3) (coordinateChart.coordinateVector i)
      (coordinateChart.coordinateVector j) y = 0 := by
  let : IsManifold (𝓡∂ 3) (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) 2 M)
  have h := VectorField.mpullback_mlieBracket (I := 𝓡∂ 3) (I' := 𝓘(ℝ, SpatialPoint))
    (f := coordinateChart.chart) (V := constantSpatialVector (spatialDirection i))
    (W := constantSpatialVector (spatialDirection j))
    ((constantSpatialVector_smooth (spatialDirection i) (coordinateChart.chart y)).mdifferentiableAt (by simp))
    ((constantSpatialVector_smooth (spatialDirection j) (coordinateChart.chart y)).mdifferentiableAt (by simp))
    (coordinateChart.chart_smooth.contMDiffAt (coordinateChart.chart.open_source.mem_nhds hy)) (by simp)
  have hzero : VectorField.mlieBracket 𝓘(ℝ, SpatialPoint)
      (constantSpatialVector (spatialDirection i)) (constantSpatialVector (spatialDirection j)) = 0 := by
    rw [← VectorField.mlieBracketWithin_univ,
      VectorField.mlieBracketWithin_eq_lieBracketWithin]
    change VectorField.lieBracketWithin ℝ (fun _ : SpatialPoint => spatialDirection i)
      (fun _ : SpatialPoint => spatialDirection j) Set.univ = 0
    rw [VectorField.lieBracketWithin_eq]
    funext x
    simp
  simpa only [hzero, VectorField.mpullback_zero, Pi.zero_apply, coordinateVector] using h.symm

theorem coordinateVector_derivative (coordinateChart : SmoothCoordinateChart M) (i : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) {f : M → ℝ}
    (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f (coordinateChart.chart.symm x)) :
    mvfderiv (I := 𝓡∂ 3) f (coordinateChart.chart.symm x)
      (coordinateChart.coordinateVector i (coordinateChart.chart.symm x)) =
      partialDerivative i (f ∘ coordinateChart.chart.symm) x := by
  rw [coordinateVector_in_chart coordinateChart i hx]
  have h := mvfderiv_comp_apply x hf
    (coordinateChart.chart_differentiable.mdifferentiableAt_symm hx) (spatialDirection i)
  rw [mvfderiv_eq_fderiv] at h
  change partialDerivative i (f ∘ coordinateChart.chart.symm) x =
    mvfderiv (I := 𝓡∂ 3) f (coordinateChart.chart.symm x)
      (coordinateChart.inverseDifferential x (spatialDirection i)) at h
  exact h.symm

theorem coordinateVector_derivative_of_eq (coordinateChart : SmoothCoordinateChart M) (i : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) {f : M → ℝ} {F : SpatialPoint → ℝ}
    (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f (coordinateChart.chart.symm x))
    (hF : ∀ z ∈ coordinateChart.chart.target, f (coordinateChart.chart.symm z) = F z) :
    mvfderiv (I := 𝓡∂ 3) f (coordinateChart.chart.symm x)
      (coordinateChart.coordinateVector i (coordinateChart.chart.symm x)) = partialDerivative i F x := by
  rw [coordinateChart.coordinateVector_derivative i hx hf]
  have hlocal : (f ∘ coordinateChart.chart.symm) =ᶠ[𝓝 x] F := by
    filter_upwards [coordinateChart.chart.open_target.mem_nhds hx] with z hz
    exact hF z hz
  exact congrArg (fun derivative => derivative (spatialDirection i)) (hlocal.fderiv_eq (𝕜 := ℝ))

theorem coordinateMetric_derivative (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (a i j : SpatialIndex) {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    mvfderiv (I := 𝓡∂ 3)
      (fun y => data.metric.inner y (coordinateChart.coordinateVector i y) (coordinateChart.coordinateVector j y))
      (coordinateChart.chart.symm x) (coordinateChart.coordinateVector a (coordinateChart.chart.symm x)) =
      partialDerivative a (fun z => coordinateChart.metricInCoordinates data z i j) x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint
      (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hy := coordinateChart.chart.map_target hx
  apply coordinateChart.coordinateVector_derivative_of_eq a hx
    (((coordinateChart.coordinateVector_smoothAt i hy).inner_bundle
      (coordinateChart.coordinateVector_smoothAt j hy)).mdifferentiableAt (by simp))
  intro z hz
  rw [coordinateChart.coordinateVector_in_chart i hz, coordinateChart.coordinateVector_in_chart j hz]
  rfl

theorem coordinateTensor_derivative (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (a i j : SpatialIndex) {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    mvfderiv (I := 𝓡∂ 3)
      (fun y => data.secondFundamentalForm y
        (coordinateChart.coordinateVector i y) (coordinateChart.coordinateVector j y))
      (coordinateChart.chart.symm x) (coordinateChart.coordinateVector a (coordinateChart.chart.symm x)) =
      partialDerivative a (fun z => coordinateChart.tensorInCoordinates data z i j) x := by
  have hy := coordinateChart.chart.map_target hx
  apply coordinateChart.coordinateVector_derivative_of_eq a hx
    (SmoothInitialData.tensorEvaluation_mdifferentiableAt
      (data.tensor_smooth.mdifferentiableAt (by simp))
      ((coordinateChart.coordinateVector_smoothAt i hy).mdifferentiableAt (by simp))
      ((coordinateChart.coordinateVector_smoothAt j hy).mdifferentiableAt (by simp)))
  intro z hz
  rw [coordinateChart.coordinateVector_in_chart i hz, coordinateChart.coordinateVector_in_chart j hz]
  rfl

end SmoothCoordinateChart

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def coordinateVector (endChart : AsymptoticEnd M) (i : SpatialIndex) : SpatialVectorField M :=
  SmoothCoordinateChart.coordinateVector (coordinateChart := endChart.toSmoothCoordinateChart)
    (i := i)

theorem chartDifferential_isInvertible (endChart : AsymptoticEnd M) {y : M}
    (hy : y ∈ endChart.chart.source) :
    (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) endChart.chart y).IsInvertible :=
  SmoothCoordinateChart.chartDifferential_isInvertible
    (coordinateChart := endChart.toSmoothCoordinateChart) (y := y) (hy := hy)

theorem coordinateVector_smoothAt (endChart : AsymptoticEnd M) (i : SpatialIndex)
    {y : M} (hy : y ∈ endChart.chart.source) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun z => TotalSpace.mk' SpatialPoint z (endChart.coordinateVector i z)) y :=
  SmoothCoordinateChart.coordinateVector_smoothAt
    (coordinateChart := endChart.toSmoothCoordinateChart) (i := i) (y := y) (hy := hy)

theorem coordinateVector_in_chart (endChart : AsymptoticEnd M) (i : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    endChart.coordinateVector i (endChart.chart.symm x) =
      endChart.inverseDifferential x (spatialDirection i) :=
  SmoothCoordinateChart.coordinateVector_in_chart
    (coordinateChart := endChart.toSmoothCoordinateChart) (i := i) (x := x) (hx := hx)

theorem coordinateVector_eq_basis (endChart : AsymptoticEnd M) (i : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    endChart.coordinateVector i (endChart.chart.symm x) = endChart.coordinateBasis hx i :=
  SmoothCoordinateChart.coordinateVector_eq_basis
    (coordinateChart := endChart.toSmoothCoordinateChart) (i := i) (x := x) (hx := hx)

theorem coordinateVector_commute (endChart : AsymptoticEnd M) (i j : SpatialIndex)
    {y : M} (hy : y ∈ endChart.chart.source) :
    VectorField.mlieBracket (𝓡∂ 3) (endChart.coordinateVector i)
      (endChart.coordinateVector j) y = 0 :=
  SmoothCoordinateChart.coordinateVector_commute
    (coordinateChart := endChart.toSmoothCoordinateChart) (i := i) (j := j) (y := y) (hy := hy)

theorem coordinateVector_derivative (endChart : AsymptoticEnd M) (i : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ endChart.chart.target) {f : M → ℝ}
    (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f (endChart.chart.symm x)) :
    mvfderiv (I := 𝓡∂ 3) f (endChart.chart.symm x)
      (endChart.coordinateVector i (endChart.chart.symm x)) =
      partialDerivative i (f ∘ endChart.chart.symm) x :=
  SmoothCoordinateChart.coordinateVector_derivative
    (coordinateChart := endChart.toSmoothCoordinateChart) (i := i) (x := x) (hx := hx) (f := f)
    (hf := hf)

theorem coordinateVector_derivative_of_eq (endChart : AsymptoticEnd M) (i : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ endChart.chart.target) {f : M → ℝ} {F : SpatialPoint → ℝ}
    (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f (endChart.chart.symm x))
    (hF : ∀ z ∈ endChart.chart.target, f (endChart.chart.symm z) = F z) :
    mvfderiv (I := 𝓡∂ 3) f (endChart.chart.symm x)
      (endChart.coordinateVector i (endChart.chart.symm x)) = partialDerivative i F x :=
  SmoothCoordinateChart.coordinateVector_derivative_of_eq
    (coordinateChart := endChart.toSmoothCoordinateChart) (i := i) (x := x) (hx := hx) (f := f)
    (F := F) (hf := hf) (hF := hF)

theorem coordinateMetric_derivative (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (a i j : SpatialIndex) {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    mvfderiv (I := 𝓡∂ 3)
      (fun y => data.metric.inner y (endChart.coordinateVector i y) (endChart.coordinateVector j y))
      (endChart.chart.symm x) (endChart.coordinateVector a (endChart.chart.symm x)) =
      partialDerivative a (fun z => endChart.metricInCoordinates data z i j) x :=
  SmoothCoordinateChart.coordinateMetric_derivative
    (coordinateChart := endChart.toSmoothCoordinateChart) (data := data) (a := a) (i := i) (j := j)
    (x := x) (hx := hx)

theorem coordinateTensor_derivative (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (a i j : SpatialIndex) {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    mvfderiv (I := 𝓡∂ 3)
      (fun y => data.secondFundamentalForm y
        (endChart.coordinateVector i y) (endChart.coordinateVector j y))
      (endChart.chart.symm x) (endChart.coordinateVector a (endChart.chart.symm x)) =
      partialDerivative a (fun z => endChart.tensorInCoordinates data z i j) x :=
  SmoothCoordinateChart.coordinateTensor_derivative
    (coordinateChart := endChart.toSmoothCoordinateChart) (data := data) (a := a) (i := i) (j := j)
    (x := x) (hx := hx)

end AsymptoticEnd


end

end JSPPenrose
