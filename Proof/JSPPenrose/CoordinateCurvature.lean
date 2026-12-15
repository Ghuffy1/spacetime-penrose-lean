module

public import JSPPenrose.CoordinateMomentum

/-!
Coordinate curvature of the metric connection. Smooth coefficient functions
on the end permit differentiation of the coordinate connection formula.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Bundle FiberBundle Manifold Module Matrix
open scoped Manifold ContDiff Topology BigOperators

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace SmoothInitialData

theorem connection_sum {ι : Type*} (data : SmoothInitialData M) (indices : Finset ι)
    (fields : ι → SpatialVectorField M) (x : M)
    (hfields : ∀ i ∈ indices, MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun y => TotalSpace.mk' SpatialPoint y (fields i y)) x) :
    data.connection (∑ i ∈ indices, fields i) x = ∑ i ∈ indices, data.connection (fields i) x := by
  classical
  revert hfields
  induction indices using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert a indices ha ih =>
    intro hfields
    have htail := fun i hi => hfields i (Finset.mem_insert_of_mem hi)
    have hsum := MDifferentiableAt.sum_section htail
    simp only [Finset.sum_insert ha]
    rw [data.connection.isCovariantDerivativeOnUniv.add
      (hfields a (Finset.mem_insert_self _ _))
      (by simpa only [Finset.sum_apply] using hsum), ih htail]

end SmoothInitialData

namespace AsymptoticEnd

theorem coordinateFrameGram_in_chart (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    data.frameGram endChart.coordinateVector (endChart.chart.symm x) =
      endChart.metricInCoordinates data x := by
  ext i j
  simp only [SmoothInitialData.frameGram, endChart.coordinateVector_in_chart i hx,
    endChart.coordinateVector_in_chart j hx]
  rfl

def connectionCoefficient (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (a i j : SpatialIndex) (y : M) : ℝ :=
  ∑ l, (data.frameGram endChart.coordinateVector y)⁻¹ a l *
    data.metric.inner y (data.connection (endChart.coordinateVector j) y (endChart.coordinateVector i y))
      (endChart.coordinateVector l y)

theorem connectionCoefficient_in_chart (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (a i j : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    endChart.connectionCoefficient data a i j (endChart.chart.symm x) =
      coordinateChristoffel (endChart.metricInCoordinates data) x a i j := by
  simp only [connectionCoefficient, endChart.coordinateFrameGram_in_chart data hx,
    endChart.connection_coordinate_pairing data i j _ hx]
  unfold coordinateChristoffel
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem coordinateFrameGram_det_ne_zero (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {y : M} (hy : y ∈ endChart.chart.source) :
    (data.frameGram endChart.coordinateVector y).det ≠ 0 := by
  have hgram := endChart.coordinateFrameGram_in_chart data (endChart.chart.map_source hy)
  simp only [endChart.chart.left_inv hy] at hgram
  rw [hgram]
  exact (endChart.metricInCoordinates_posDef data (endChart.chart.map_source hy)).det_pos.ne'

theorem coordinateFrameInverse_smoothAt (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (a b : SpatialIndex) {y : M} (hy : y ∈ endChart.chart.source) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun z => (data.frameGram endChart.coordinateVector z)⁻¹ a b) y := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint
      (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  apply contMDiffAt_matrix_inverse_entry _ (endChart.coordinateFrameGram_det_ne_zero data hy) a b
  intro i j
  exact (endChart.coordinateVector_smoothAt i hy).inner_bundle
    (endChart.coordinateVector_smoothAt j hy)

theorem connectionCoefficient_smoothAt (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (a i j : SpatialIndex) {y : M} (hy : y ∈ endChart.chart.source) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (endChart.connectionCoefficient data a i j) y := by
  apply ContMDiffAt.sum
  intro l _
  exact (endChart.coordinateFrameInverse_smoothAt data a l hy).mul
    (data.connection_pairing_smooth (endChart.coordinateVector_smoothAt i hy)
      (endChart.coordinateVector_smoothAt j hy) (endChart.coordinateVector_smoothAt l hy))

theorem connection_eq_coefficient_sum (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (i j : SpatialIndex) {y : M} (hy : y ∈ endChart.chart.source) :
    data.connection (endChart.coordinateVector j) y (endChart.coordinateVector i y) =
      ∑ a, endChart.connectionCoefficient data a i j y • endChart.coordinateVector a y := by
  have h := endChart.connection_coordinate_formula data i j (endChart.chart.map_source hy)
  have hcoeff (a : SpatialIndex) :=
    endChart.connectionCoefficient_in_chart data a i j (endChart.chart.map_source hy)
  simp only [endChart.chart.left_inv hy] at hcoeff
  have hpoint :
      data.connection (endChart.coordinateVector j) y (endChart.coordinateVector i y) =
        ∑ a, coordinateChristoffel (endChart.metricInCoordinates data) (endChart.chart y) a i j •
          endChart.coordinateVector a y :=
    Eq.mp (congrArg (fun z : M =>
      data.connection (endChart.coordinateVector j) z (endChart.coordinateVector i z) =
        ∑ a, coordinateChristoffel (endChart.metricInCoordinates data) (endChart.chart y) a i j •
          endChart.coordinateVector a z) (endChart.chart.left_inv hy)) h
  simpa only [← hcoeff] using hpoint

theorem connectionCoefficient_derivative (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (a i j l : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    mvfderiv (I := 𝓡∂ 3) (endChart.connectionCoefficient data a i j)
      (endChart.chart.symm x) (endChart.coordinateVector l (endChart.chart.symm x)) =
      partialDerivative l (fun z => coordinateChristoffel (endChart.metricInCoordinates data) z a i j) x := by
  apply endChart.coordinateVector_derivative_of_eq l hx
    ((endChart.connectionCoefficient_smoothAt data a i j (endChart.chart.map_target hx)).mdifferentiableAt (by simp))
  intro z hz
  exact endChart.connectionCoefficient_in_chart data a i j hz

theorem connection_twice_coordinates (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (i j k : SpatialIndex) {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    data.connection
      (fun y => data.connection (endChart.coordinateVector k) y (endChart.coordinateVector j y))
      (endChart.chart.symm x) (endChart.coordinateVector i (endChart.chart.symm x)) =
      ∑ a, (coordinateChristoffel (endChart.metricInCoordinates data) x a j k •
        (∑ b, coordinateChristoffel (endChart.metricInCoordinates data) x b i a •
          endChart.coordinateVector b (endChart.chart.symm x)) +
        partialDerivative i (fun z => coordinateChristoffel (endChart.metricInCoordinates data) z a j k) x •
          endChart.coordinateVector a (endChart.chart.symm x)) := by
  let p := endChart.chart.symm x
  have hy : p ∈ endChart.chart.source := endChart.chart.map_target hx
  let coefficients := fun a => endChart.connectionCoefficient data a j k
  let field : SpatialVectorField M := ∑ a, coefficients a • endChart.coordinateVector a
  have hcoeff (a : SpatialIndex) := endChart.connectionCoefficient_smoothAt data a j k hy
  have hvector (a : SpatialIndex) := endChart.coordinateVector_smoothAt a hy
  have hterm (a : SpatialIndex) : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y ((coefficients a • endChart.coordinateVector a) y)) p :=
    (hcoeff a).smul_section (hvector a)
  have hfield : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (field y)) p := by
    simpa only [field, Finset.sum_apply] using
      ContMDiffAt.sum_section (s := Finset.univ) (fun a _ => hterm a)
  have hcongr :
      data.connection
        (fun y => data.connection (endChart.coordinateVector k) y (endChart.coordinateVector j y)) p =
      data.connection field p := by
    apply data.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((data.connection_apply_smooth (hvector j) (hvector k)).mdifferentiableAt (by simp))
      (hfield.mdifferentiableAt (by simp)) (by simp)
    filter_upwards [endChart.chart.open_source.mem_nhds hy] with y hys
    simpa only [field, coefficients, Finset.sum_apply, Pi.smul_apply'] using
      endChart.connection_eq_coefficient_sum data j k hys
  change data.connection _ p (endChart.coordinateVector i p) = _
  rw [hcongr]
  change data.connection (∑ a, coefficients a • endChart.coordinateVector a) p
    (endChart.coordinateVector i p) = _
  rw [data.connection_sum Finset.univ _ p
    (fun a _ => (hterm a).mdifferentiableAt (by simp))]
  simp only [_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  have hleibniz := congrArg (fun derivative => derivative (endChart.coordinateVector i p))
    (data.connection.isCovariantDerivativeOnUniv.leibniz
      ((hvector a).mdifferentiableAt (by simp)) ((hcoeff a).mdifferentiableAt (by simp)))
  calc
    data.connection (coefficients a • endChart.coordinateVector a) p (endChart.coordinateVector i p) =
        coefficients a p • data.connection (endChart.coordinateVector a) p (endChart.coordinateVector i p) +
          mvfderiv (I := 𝓡∂ 3) (coefficients a) p (endChart.coordinateVector i p) •
            endChart.coordinateVector a p := by
      simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] using hleibniz
    _ = _ := by
      dsimp only [p, coefficients]
      rw [endChart.connectionCoefficient_in_chart data a j k hx,
        endChart.connectionCoefficient_derivative data a j k i hx,
        endChart.connection_coordinate_formula data i a hx]

def riemannComponent (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (x : SpatialPoint) (a i j k : SpatialIndex) : ℝ :=
  partialDerivative i (fun z => coordinateChristoffel (endChart.metricInCoordinates data) z a j k) x -
    partialDerivative j (fun z => coordinateChristoffel (endChart.metricInCoordinates data) z a i k) x +
    ∑ b, (coordinateChristoffel (endChart.metricInCoordinates data) x b j k *
      coordinateChristoffel (endChart.metricInCoordinates data) x a i b -
      coordinateChristoffel (endChart.metricInCoordinates data) x b i k *
      coordinateChristoffel (endChart.metricInCoordinates data) x a j b)

theorem riemannTensor_coordinateComponent (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (a i j k : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    (endChart.coordinateBasis hx).repr
      (data.riemannTensor (endChart.chart.symm x)
        (endChart.coordinateVector i (endChart.chart.symm x))
        (endChart.coordinateVector j (endChart.chart.symm x))
        (endChart.coordinateVector k (endChart.chart.symm x))) a =
      endChart.riemannComponent data x a i j k := by
  have hy := endChart.chart.map_target hx
  have hfield (b : SpatialIndex) := endChart.coordinateVector_smoothAt b hy
  rw [data.riemannTensor_eq (hfield i) (hfield j) (hfield k)]
  change (endChart.coordinateBasis hx).repr
    (data.connection
        (fun y => data.connection (endChart.coordinateVector k) y (endChart.coordinateVector j y))
        (endChart.chart.symm x) (endChart.coordinateVector i (endChart.chart.symm x)) -
      data.connection
        (fun y => data.connection (endChart.coordinateVector k) y (endChart.coordinateVector i y))
        (endChart.chart.symm x) (endChart.coordinateVector j (endChart.chart.symm x)) -
      data.connection (endChart.coordinateVector k) (endChart.chart.symm x)
        (VectorField.mlieBracket (𝓡∂ 3) (endChart.coordinateVector i)
          (endChart.coordinateVector j) (endChart.chart.symm x))) a = _
  rw [endChart.coordinateVector_commute i j hy, map_zero, sub_zero,
    endChart.connection_twice_coordinates data i j k hx,
    endChart.connection_twice_coordinates data j i k hx]
  simp [-AsymptoticEnd.coordinateBasis_apply, riemannComponent,
    endChart.coordinateVector_eq_basis _ hx, Finsupp.single_apply,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_comm]
  ring

end AsymptoticEnd

end

end JSPPenrose
