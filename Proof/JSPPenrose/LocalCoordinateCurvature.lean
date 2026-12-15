module

public import JSPPenrose.CoordinateCurvature
public import JSPPenrose.LocalCoordinateMomentum

/-!
Curvature correspondence on any genuine smooth coordinate chart.
The proof reuses the existing coordinate connection and finite sums.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Bundle FiberBundle Manifold Module Matrix
open scoped Manifold ContDiff Topology BigOperators

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace SmoothCoordinateChart

theorem coordinateFrameGram_in_chart (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    data.frameGram coordinateChart.coordinateVector (coordinateChart.chart.symm x) =
      coordinateChart.metricInCoordinates data x := by
  ext i j
  simp only [SmoothInitialData.frameGram, coordinateChart.coordinateVector_in_chart i hx,
    coordinateChart.coordinateVector_in_chart j hx]
  rfl

def connectionCoefficient (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (a i j : SpatialIndex) (y : M) : ℝ :=
  ∑ l, (data.frameGram coordinateChart.coordinateVector y)⁻¹ a l *
    data.metric.inner y (data.connection (coordinateChart.coordinateVector j) y (coordinateChart.coordinateVector i y))
      (coordinateChart.coordinateVector l y)

theorem connectionCoefficient_in_chart (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (a i j : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    coordinateChart.connectionCoefficient data a i j (coordinateChart.chart.symm x) =
      coordinateChristoffel (coordinateChart.metricInCoordinates data) x a i j := by
  simp only [connectionCoefficient, coordinateChart.coordinateFrameGram_in_chart data hx,
    coordinateChart.connection_coordinate_pairing data i j _ hx]
  unfold coordinateChristoffel
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem coordinateFrameGram_det_ne_zero (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {y : M} (hy : y ∈ coordinateChart.chart.source) :
    (data.frameGram coordinateChart.coordinateVector y).det ≠ 0 := by
  have hgram := coordinateChart.coordinateFrameGram_in_chart data (coordinateChart.chart.map_source hy)
  simp only [coordinateChart.chart.left_inv hy] at hgram
  rw [hgram]
  exact (coordinateChart.metricInCoordinates_posDef data (coordinateChart.chart.map_source hy)).det_pos.ne'

theorem coordinateFrameInverse_smoothAt (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (a b : SpatialIndex) {y : M} (hy : y ∈ coordinateChart.chart.source) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun z => (data.frameGram coordinateChart.coordinateVector z)⁻¹ a b) y := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint
      (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  apply contMDiffAt_matrix_inverse_entry _ (coordinateChart.coordinateFrameGram_det_ne_zero data hy) a b
  intro i j
  exact (coordinateChart.coordinateVector_smoothAt i hy).inner_bundle
    (coordinateChart.coordinateVector_smoothAt j hy)

theorem connectionCoefficient_smoothAt (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (a i j : SpatialIndex) {y : M} (hy : y ∈ coordinateChart.chart.source) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (coordinateChart.connectionCoefficient data a i j) y := by
  apply ContMDiffAt.sum
  intro l _
  exact (coordinateChart.coordinateFrameInverse_smoothAt data a l hy).mul
    (data.connection_pairing_smooth (coordinateChart.coordinateVector_smoothAt i hy)
      (coordinateChart.coordinateVector_smoothAt j hy) (coordinateChart.coordinateVector_smoothAt l hy))

theorem connection_eq_coefficient_sum (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (i j : SpatialIndex) {y : M} (hy : y ∈ coordinateChart.chart.source) :
    data.connection (coordinateChart.coordinateVector j) y (coordinateChart.coordinateVector i y) =
      ∑ a, coordinateChart.connectionCoefficient data a i j y • coordinateChart.coordinateVector a y := by
  have h := coordinateChart.connection_coordinate_formula data i j (coordinateChart.chart.map_source hy)
  have hcoeff (a : SpatialIndex) :=
    coordinateChart.connectionCoefficient_in_chart data a i j (coordinateChart.chart.map_source hy)
  simp only [coordinateChart.chart.left_inv hy] at hcoeff
  have hpoint :
      data.connection (coordinateChart.coordinateVector j) y (coordinateChart.coordinateVector i y) =
        ∑ a, coordinateChristoffel (coordinateChart.metricInCoordinates data) (coordinateChart.chart y) a i j •
          coordinateChart.coordinateVector a y :=
    Eq.mp (congrArg (fun z : M =>
      data.connection (coordinateChart.coordinateVector j) z (coordinateChart.coordinateVector i z) =
        ∑ a, coordinateChristoffel (coordinateChart.metricInCoordinates data) (coordinateChart.chart y) a i j •
          coordinateChart.coordinateVector a z) (coordinateChart.chart.left_inv hy)) h
  simpa only [← hcoeff] using hpoint

theorem connectionCoefficient_derivative (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (a i j l : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    mvfderiv (I := 𝓡∂ 3) (coordinateChart.connectionCoefficient data a i j)
      (coordinateChart.chart.symm x) (coordinateChart.coordinateVector l (coordinateChart.chart.symm x)) =
      partialDerivative l (fun z => coordinateChristoffel (coordinateChart.metricInCoordinates data) z a i j) x := by
  apply coordinateChart.coordinateVector_derivative_of_eq l hx
    ((coordinateChart.connectionCoefficient_smoothAt data a i j (coordinateChart.chart.map_target hx)).mdifferentiableAt (by simp))
  intro z hz
  exact coordinateChart.connectionCoefficient_in_chart data a i j hz

theorem connection_twice_coordinates (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (i j k : SpatialIndex) {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    data.connection
      (fun y => data.connection (coordinateChart.coordinateVector k) y (coordinateChart.coordinateVector j y))
      (coordinateChart.chart.symm x) (coordinateChart.coordinateVector i (coordinateChart.chart.symm x)) =
      ∑ a, (coordinateChristoffel (coordinateChart.metricInCoordinates data) x a j k •
        (∑ b, coordinateChristoffel (coordinateChart.metricInCoordinates data) x b i a •
          coordinateChart.coordinateVector b (coordinateChart.chart.symm x)) +
        partialDerivative i (fun z => coordinateChristoffel (coordinateChart.metricInCoordinates data) z a j k) x •
          coordinateChart.coordinateVector a (coordinateChart.chart.symm x)) := by
  let p := coordinateChart.chart.symm x
  have hy : p ∈ coordinateChart.chart.source := coordinateChart.chart.map_target hx
  let coefficients := fun a => coordinateChart.connectionCoefficient data a j k
  let field : SpatialVectorField M := ∑ a, coefficients a • coordinateChart.coordinateVector a
  have hcoeff (a : SpatialIndex) := coordinateChart.connectionCoefficient_smoothAt data a j k hy
  have hvector (a : SpatialIndex) := coordinateChart.coordinateVector_smoothAt a hy
  have hterm (a : SpatialIndex) : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y ((coefficients a • coordinateChart.coordinateVector a) y)) p :=
    (hcoeff a).smul_section (hvector a)
  have hfield : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (field y)) p := by
    simpa only [field, Finset.sum_apply] using
      ContMDiffAt.sum_section (s := Finset.univ) (fun a _ => hterm a)
  have hcongr :
      data.connection
        (fun y => data.connection (coordinateChart.coordinateVector k) y (coordinateChart.coordinateVector j y)) p =
      data.connection field p := by
    apply data.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((data.connection_apply_smooth (hvector j) (hvector k)).mdifferentiableAt (by simp))
      (hfield.mdifferentiableAt (by simp)) (by simp)
    filter_upwards [coordinateChart.chart.open_source.mem_nhds hy] with y hys
    simpa only [field, coefficients, Finset.sum_apply, Pi.smul_apply'] using
      coordinateChart.connection_eq_coefficient_sum data j k hys
  change data.connection _ p (coordinateChart.coordinateVector i p) = _
  rw [hcongr]
  change data.connection (∑ a, coefficients a • coordinateChart.coordinateVector a) p
    (coordinateChart.coordinateVector i p) = _
  rw [data.connection_sum Finset.univ _ p
    (fun a _ => (hterm a).mdifferentiableAt (by simp))]
  simp only [_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  have hleibniz := congrArg (fun derivative => derivative (coordinateChart.coordinateVector i p))
    (data.connection.isCovariantDerivativeOnUniv.leibniz
      ((hvector a).mdifferentiableAt (by simp)) ((hcoeff a).mdifferentiableAt (by simp)))
  calc
    data.connection (coefficients a • coordinateChart.coordinateVector a) p (coordinateChart.coordinateVector i p) =
        coefficients a p • data.connection (coordinateChart.coordinateVector a) p (coordinateChart.coordinateVector i p) +
          mvfderiv (I := 𝓡∂ 3) (coefficients a) p (coordinateChart.coordinateVector i p) •
            coordinateChart.coordinateVector a p := by
      simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] using hleibniz
    _ = _ := by
      dsimp only [p, coefficients]
      rw [coordinateChart.connectionCoefficient_in_chart data a j k hx,
        coordinateChart.connectionCoefficient_derivative data a j k i hx,
        coordinateChart.connection_coordinate_formula data i a hx]

def riemannComponent (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (x : SpatialPoint) (a i j k : SpatialIndex) : ℝ :=
  partialDerivative i (fun z => coordinateChristoffel (coordinateChart.metricInCoordinates data) z a j k) x -
    partialDerivative j (fun z => coordinateChristoffel (coordinateChart.metricInCoordinates data) z a i k) x +
    ∑ b, (coordinateChristoffel (coordinateChart.metricInCoordinates data) x b j k *
      coordinateChristoffel (coordinateChart.metricInCoordinates data) x a i b -
      coordinateChristoffel (coordinateChart.metricInCoordinates data) x b i k *
      coordinateChristoffel (coordinateChart.metricInCoordinates data) x a j b)

theorem riemannTensor_coordinateComponent (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (a i j k : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    (coordinateChart.coordinateBasis hx).repr
      (data.riemannTensor (coordinateChart.chart.symm x)
        (coordinateChart.coordinateVector i (coordinateChart.chart.symm x))
        (coordinateChart.coordinateVector j (coordinateChart.chart.symm x))
        (coordinateChart.coordinateVector k (coordinateChart.chart.symm x))) a =
      coordinateChart.riemannComponent data x a i j k := by
  have hy := coordinateChart.chart.map_target hx
  have hfield (b : SpatialIndex) := coordinateChart.coordinateVector_smoothAt b hy
  rw [data.riemannTensor_eq (hfield i) (hfield j) (hfield k)]
  change (coordinateChart.coordinateBasis hx).repr
    (data.connection
        (fun y => data.connection (coordinateChart.coordinateVector k) y (coordinateChart.coordinateVector j y))
        (coordinateChart.chart.symm x) (coordinateChart.coordinateVector i (coordinateChart.chart.symm x)) -
      data.connection
        (fun y => data.connection (coordinateChart.coordinateVector k) y (coordinateChart.coordinateVector i y))
        (coordinateChart.chart.symm x) (coordinateChart.coordinateVector j (coordinateChart.chart.symm x)) -
      data.connection (coordinateChart.coordinateVector k) (coordinateChart.chart.symm x)
        (VectorField.mlieBracket (𝓡∂ 3) (coordinateChart.coordinateVector i)
          (coordinateChart.coordinateVector j) (coordinateChart.chart.symm x))) a = _
  rw [coordinateChart.coordinateVector_commute i j hy, map_zero, sub_zero,
    coordinateChart.connection_twice_coordinates data i j k hx,
    coordinateChart.connection_twice_coordinates data j i k hx]
  simp [-SmoothCoordinateChart.coordinateBasis_apply, riemannComponent,
    coordinateChart.coordinateVector_eq_basis _ hx, Finsupp.single_apply,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_comm] <;> ring

end SmoothCoordinateChart

end

end JSPPenrose
