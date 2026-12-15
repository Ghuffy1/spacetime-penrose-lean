module

public import JSPPenrose.SurfaceScalarCurvature
public import JSPPenrose.SurfaceLaplacianCoordinates

/-!
The induced surface Riemann tensor is the curvature of the actual
coordinate Christoffel symbols. Tracing gives the coordinate Ricci,
scalar, and Gaussian curvature formulas of the two-dimensional metric.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open Filter Matrix
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise

def coordinateRiemann (metric : MetricField) (point : SurfacePoint)
    (upper first second last : Fin 2) : ℝ :=
  partialDerivative first (fun other => coordinateChristoffel metric other upper second last) point -
    partialDerivative second (fun other => coordinateChristoffel metric other upper first last) point +
    ∑ middle, (coordinateChristoffel metric point middle second last *
      coordinateChristoffel metric point upper first middle -
      coordinateChristoffel metric point middle first last *
      coordinateChristoffel metric point upper second middle)

def coordinateRicci (metric : MetricField) (point : SurfacePoint) (first second : Fin 2) : ℝ :=
  ∑ upper, coordinateRiemann metric point upper upper second first

def coordinateScalarCurvature (metric : MetricField) (point : SurfacePoint) : ℝ :=
  ∑ first, ∑ second, (metric point)⁻¹ first second * coordinateRicci metric point first second

def coordinateGaussCurvature (metric : MetricField) (point : SurfacePoint) : ℝ :=
  coordinateScalarCurvature metric point / 2

theorem coordinateChristoffel_contDiffAt {metric : MetricField} {point : SurfacePoint}
    (hsmooth : ContDiffAt ℝ ∞ metric point) (hdet : (metric point).det ≠ 0)
    (upper first second : Fin 2) :
    ContDiffAt ℝ ∞ (fun other => coordinateChristoffel metric other upper first second) point := by
  have hinverse := inverse_contDiffAt hsmooth hdet
  have hentry (row column : Fin 2) :
      ContDiffAt ℝ ∞ (fun other => metric other row column) point :=
    (entryMap row column).contDiff.contDiffAt.comp point hsmooth
  have hpartial (direction row column : Fin 2) :
      ContDiffAt ℝ ∞ (partialDerivative direction (fun other => metric other row column)) point :=
    ((hentry row column).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  unfold coordinateChristoffel
  apply ContDiffAt.div_const
  apply ContDiffAt.sum
  intro lower _
  exact ((entryMap upper lower).contDiff.contDiffAt.comp point hinverse).mul
    (((hpartial first lower second).add (hpartial second first lower)).sub
      (hpartial lower first second))

theorem coordinateRiemann_contDiffAt {metric : MetricField} {point : SurfacePoint}
    (hsmooth : ContDiffAt ℝ ∞ metric point) (hdet : (metric point).det ≠ 0)
    (upper first second last : Fin 2) :
    ContDiffAt ℝ ∞ (fun other => coordinateRiemann metric other upper first second last) point := by
  have hchristoffel := coordinateChristoffel_contDiffAt hsmooth hdet
  have hpartial (direction upper first second : Fin 2) :
      ContDiffAt ℝ ∞ (partialDerivative direction
        (fun other => coordinateChristoffel metric other upper first second)) point :=
    ((hchristoffel upper first second).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact ((hpartial first upper second last).sub (hpartial second upper first last)).add
    (ContDiffAt.sum fun middle _ =>
      ((hchristoffel middle second last).mul (hchristoffel upper first middle)).sub
        ((hchristoffel middle first last).mul (hchristoffel upper second middle)))

end

end JSPPenrose.SurfaceCalculus

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle FiberBundle Filter Manifold Matrix Module Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem surfaceConnection_sum {ι : Type*} (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (indices : Finset ι) (fields : ι → SurfaceVectorField S) (point : S)
    (hfields : ∀ index ∈ indices, MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun other => TotalSpace.mk' SurfacePoint other (fields index other)) point) :
    surface.surfaceConnection data (∑ index ∈ indices, fields index) point =
      ∑ index ∈ indices, surface.surfaceConnection data (fields index) point := by
  classical
  revert hfields
  induction indices using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert index indices hindex ih =>
    intro hfields
    have htail := fun other hother => hfields other (Finset.mem_insert_of_mem hother)
    have hsum := MDifferentiableAt.sum_section htail
    simp only [Finset.sum_insert hindex]
    rw [(surface.surfaceConnection data).isCovariantDerivativeOnUniv.add
      (hfields index (Finset.mem_insert_self _ _))
      (by simpa only [Finset.sum_apply] using hsum), ih htail]

def surfaceChristoffelFunction (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (upper first second : Fin 2) (point : S) : ℝ :=
  SurfaceCalculus.coordinateChristoffel (surface.surfaceChartMetric data center)
    ((chartAt SurfacePoint center) point) upper first second

theorem surfaceChristoffelFunction_in_chart (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (upper first second : Fin 2)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    surface.surfaceChristoffelFunction data center upper first second
      ((chartAt SurfacePoint center).symm coordinate) =
      SurfaceCalculus.coordinateChristoffel (surface.surfaceChartMetric data center)
        coordinate upper first second := by
  simp only [surfaceChristoffelFunction, (chartAt SurfacePoint center).right_inv hcoordinate]

theorem surfaceChristoffelFunction_smoothAt (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (upper first second : Fin 2)
    {point : S} (hpoint : point ∈ (chartAt SurfacePoint center).source) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (surface.surfaceChristoffelFunction data center upper first second) point := by
  have htarget := (chartAt SurfacePoint center).map_source hpoint
  have hcoordinate := SurfaceCalculus.coordinateChristoffel_contDiffAt
    (surface.surfaceChartMetric_contDiffAt data center htarget)
    (surface.surfaceChartMetric_posDef data center htarget).det_pos.ne' upper first second
  exact hcoordinate.contMDiffAt.comp point
    ((contMDiffOn_chart (I := 𝓡 2) (x := center)).contMDiffAt
      ((chartAt SurfacePoint center).open_source.mem_nhds hpoint))

theorem surfaceChristoffelFunction_derivative (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (upper first second direction : Fin 2)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    mvfderiv (I := 𝓡 2) (surface.surfaceChristoffelFunction data center upper first second)
      ((chartAt SurfacePoint center).symm coordinate)
      (surfaceCoordinateVector center direction ((chartAt SurfacePoint center).symm coordinate)) =
      SurfaceCalculus.partialDerivative direction (fun other =>
        SurfaceCalculus.coordinateChristoffel (surface.surfaceChartMetric data center)
          other upper first second) coordinate := by
  apply surfaceCoordinateVector_derivative_of_eq center direction hcoordinate
    ((surface.surfaceChristoffelFunction_smoothAt data center upper first second
      ((chartAt SurfacePoint center).map_target hcoordinate)).mdifferentiableAt (by simp))
  intro other hother
  simp only [surfaceChristoffelFunction, (chartAt SurfacePoint center).right_inv hother]

theorem surfaceConnection_eq_ChristoffelFunction_sum (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (first second : Fin 2)
    {point : S} (hpoint : point ∈ (chartAt SurfacePoint center).source) :
    surface.surfaceConnection data (surfaceCoordinateVector center second) point
      (surfaceCoordinateVector center first point) =
      ∑ upper, surface.surfaceChristoffelFunction data center upper first second point •
        surfaceCoordinateVector center upper point := by
  have h := surface.surfaceConnection_coordinate_formula data center first second
    ((chartAt SurfacePoint center).map_source hpoint)
  have hinverse : (chartAt SurfacePoint center).symm ((chartAt SurfacePoint center) point) = point :=
    (chartAt SurfacePoint center).left_inv hpoint
  rw [hinverse] at h
  simpa only [surfaceChristoffelFunction] using h

theorem surfaceConnection_twice_coordinates (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (first second last : Fin 2)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    surface.surfaceConnection data
      (fun other => surface.surfaceConnection data (surfaceCoordinateVector center last) other
        (surfaceCoordinateVector center second other)) ((chartAt SurfacePoint center).symm coordinate)
      (surfaceCoordinateVector center first ((chartAt SurfacePoint center).symm coordinate)) =
      ∑ upper, (SurfaceCalculus.coordinateChristoffel (surface.surfaceChartMetric data center)
          coordinate upper second last •
        (∑ lower, SurfaceCalculus.coordinateChristoffel (surface.surfaceChartMetric data center)
          coordinate lower first upper •
          surfaceCoordinateVector center lower ((chartAt SurfacePoint center).symm coordinate)) +
        SurfaceCalculus.partialDerivative first (fun other =>
          SurfaceCalculus.coordinateChristoffel (surface.surfaceChartMetric data center)
            other upper second last) coordinate •
          surfaceCoordinateVector center upper ((chartAt SurfacePoint center).symm coordinate)) := by
  let point := (chartAt SurfacePoint center).symm coordinate
  have hpoint : point ∈ (chartAt SurfacePoint center).source :=
    (chartAt SurfacePoint center).map_target hcoordinate
  let coefficient := fun upper => surface.surfaceChristoffelFunction data center upper second last
  let field : SurfaceVectorField S := ∑ upper, coefficient upper • surfaceCoordinateVector center upper
  have hcoefficient (upper : Fin 2) :=
    surface.surfaceChristoffelFunction_smoothAt data center upper second last hpoint
  have hvector (index : Fin 2) := surfaceCoordinateVector_smoothAt center index hpoint
  have hterm (index : Fin 2) : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other
        ((coefficient index • surfaceCoordinateVector center index) other)) point :=
    (hcoefficient index).smul_section (hvector index)
  have hfield : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (field other)) point := by
    simpa only [field, Finset.sum_apply] using
      ContMDiffAt.sum_section (s := Finset.univ) (fun index _ => hterm index)
  have hcongr : surface.surfaceConnection data
      (fun other => surface.surfaceConnection data (surfaceCoordinateVector center last) other
        (surfaceCoordinateVector center second other)) point =
      surface.surfaceConnection data field point := by
    apply (surface.surfaceConnection data).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((surface.surfaceConnection_apply_smoothAt data (hvector second) (hvector last)).mdifferentiableAt
        (by simp)) (hfield.mdifferentiableAt (by simp)) (by simp)
    filter_upwards [(chartAt SurfacePoint center).open_source.mem_nhds hpoint] with other hother
    simpa only [field, coefficient, Finset.sum_apply, Pi.smul_apply'] using
      surface.surfaceConnection_eq_ChristoffelFunction_sum data center second last hother
  change surface.surfaceConnection data _ point (surfaceCoordinateVector center first point) = _
  rw [hcongr]
  change surface.surfaceConnection data (∑ upper, coefficient upper • surfaceCoordinateVector center upper)
    point (surfaceCoordinateVector center first point) = _
  rw [surface.surfaceConnection_sum data Finset.univ _ point
    (fun index _ => (hterm index).mdifferentiableAt (by simp))]
  simp only [_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro upper _
  have hleibniz := congrArg (fun derivative => derivative (surfaceCoordinateVector center first point))
    ((surface.surfaceConnection data).isCovariantDerivativeOnUniv.leibniz
      ((hvector upper).mdifferentiableAt (by simp)) ((hcoefficient upper).mdifferentiableAt (by simp)))
  calc
    _ = coefficient upper point • surface.surfaceConnection data (surfaceCoordinateVector center upper)
          point (surfaceCoordinateVector center first point) +
        mvfderiv (I := 𝓡 2) (coefficient upper) point
          (surfaceCoordinateVector center first point) • surfaceCoordinateVector center upper point := by
      simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] using hleibniz
    _ = _ := by
      dsimp only [point, coefficient]
      rw [surface.surfaceChristoffelFunction_in_chart data center upper second last hcoordinate,
        surface.surfaceChristoffelFunction_derivative data center upper second last first hcoordinate,
        surface.surfaceConnection_coordinate_formula data center first upper hcoordinate]

theorem surfaceRiemannTensor_coordinateComponent (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (upper first second last : Fin 2)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    (surfaceCoordinateBasis center hcoordinate).repr
      (surface.surfaceRiemannTensor data ((chartAt SurfacePoint center).symm coordinate)
        (surfaceCoordinateVector center first ((chartAt SurfacePoint center).symm coordinate))
        (surfaceCoordinateVector center second ((chartAt SurfacePoint center).symm coordinate))
        (surfaceCoordinateVector center last ((chartAt SurfacePoint center).symm coordinate))) upper =
      SurfaceCalculus.coordinateRiemann (surface.surfaceChartMetric data center)
        coordinate upper first second last := by
  have hpoint := (chartAt SurfacePoint center).map_target hcoordinate
  have hfield (index : Fin 2) := surfaceCoordinateVector_smoothAt center index hpoint
  rw [surface.surfaceRiemannTensor_eq data (hfield first) (hfield second) (hfield last)]
  change (surfaceCoordinateBasis center hcoordinate).repr
    (surface.surfaceConnection data
        (fun other => surface.surfaceConnection data (surfaceCoordinateVector center last) other
          (surfaceCoordinateVector center second other)) ((chartAt SurfacePoint center).symm coordinate)
        (surfaceCoordinateVector center first ((chartAt SurfacePoint center).symm coordinate)) -
      surface.surfaceConnection data
        (fun other => surface.surfaceConnection data (surfaceCoordinateVector center last) other
          (surfaceCoordinateVector center first other)) ((chartAt SurfacePoint center).symm coordinate)
        (surfaceCoordinateVector center second ((chartAt SurfacePoint center).symm coordinate)) -
      surface.surfaceConnection data (surfaceCoordinateVector center last)
        ((chartAt SurfacePoint center).symm coordinate)
        (VectorField.mlieBracket (𝓡 2) (surfaceCoordinateVector center first)
          (surfaceCoordinateVector center second) ((chartAt SurfacePoint center).symm coordinate))) upper = _
  rw [surfaceCoordinateVector_commute center first second hpoint, map_zero, sub_zero,
    surface.surfaceConnection_twice_coordinates data center first second last hcoordinate,
    surface.surfaceConnection_twice_coordinates data center second first last hcoordinate]
  fin_cases upper <;>
    simp [-surfaceCoordinateBasis_apply, SurfaceCalculus.coordinateRiemann,
      surfaceCoordinateVector_eq_basis center hcoordinate, Finsupp.single_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_comm] <;> ring

theorem surfaceRicciTensor_eq_coordinates (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (first second : Fin 2)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    surface.surfaceRicciTensor data ((chartAt SurfacePoint center).symm coordinate)
      (surfaceCoordinateVector center first ((chartAt SurfacePoint center).symm coordinate))
      (surfaceCoordinateVector center second ((chartAt SurfacePoint center).symm coordinate)) =
      SurfaceCalculus.coordinateRicci (surface.surfaceChartMetric data center) coordinate first second := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  change LinearMap.trace ℝ (SurfaceTangent ((chartAt SurfacePoint center).symm coordinate)) _ = _
  rw [LinearMap.trace_eq_matrix_trace ℝ (surfaceCoordinateBasis center hcoordinate)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  change (∑ upper, (surfaceCoordinateBasis center hcoordinate).repr
    (surface.surfaceRiemannTensor data ((chartAt SurfacePoint center).symm coordinate)
      (surfaceCoordinateBasis center hcoordinate upper)
      (surfaceCoordinateVector center second ((chartAt SurfacePoint center).symm coordinate))
      (surfaceCoordinateVector center first ((chartAt SurfacePoint center).symm coordinate))) upper) = _
  simp only [← surfaceCoordinateVector_eq_basis center hcoordinate,
    surface.surfaceRiemannTensor_coordinateComponent data center _ _ _ _ hcoordinate]
  rfl

theorem surfaceScalarCurvature_eq_coordinates (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    surface.surfaceScalarCurvature data ((chartAt SurfacePoint center).symm coordinate) =
      SurfaceCalculus.coordinateScalarCurvature (surface.surfaceChartMetric data center) coordinate := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  rw [surfaceScalarCurvature, MetricContraction.trace_eq_inverse_gram
    (surfaceCoordinateBasis center hcoordinate), surface.surfaceChartMetric_gram data center hcoordinate]
  simp only [← surfaceCoordinateVector_eq_basis center hcoordinate,
    surface.surfaceRicciTensor_eq_coordinates data center _ _ hcoordinate]
  rfl

theorem gaussCurvature_eq_coordinates (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    surface.gaussCurvature data ((chartAt SurfacePoint center).symm coordinate) =
      SurfaceCalculus.coordinateGaussCurvature (surface.surfaceChartMetric data center) coordinate := by
  unfold gaussCurvature SurfaceCalculus.coordinateGaussCurvature
  rw [surface.surfaceScalarCurvature_eq_coordinates data center hcoordinate]

theorem gaussCurvature_smooth (surface : EmbeddedSurface M S) (data : SmoothInitialData M) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (surface.gaussCurvature data) := by
  intro point
  have hsource : point ∈ (chartAt SurfacePoint point).source := mem_chart_source SurfacePoint point
  have htarget := (chartAt SurfacePoint point).map_source hsource
  have hmetric := surface.surfaceChartMetric_contDiffAt data point htarget
  have hdet := (surface.surfaceChartMetric_posDef data point htarget).det_pos.ne'
  have hcoordinate : ContDiffAt ℝ ∞
      (SurfaceCalculus.coordinateGaussCurvature (surface.surfaceChartMetric data point))
      ((chartAt SurfacePoint point) point) := by
    have hinverse := SurfaceCalculus.inverse_contDiffAt hmetric hdet
    unfold SurfaceCalculus.coordinateGaussCurvature SurfaceCalculus.coordinateScalarCurvature
      SurfaceCalculus.coordinateRicci
    apply ContDiffAt.div_const
    apply ContDiffAt.sum
    intro first _
    apply ContDiffAt.sum
    intro second _
    exact ((SurfaceCalculus.entryMap first second).contDiff.contDiffAt.comp _ hinverse).mul
      (ContDiffAt.sum fun upper _ =>
        SurfaceCalculus.coordinateRiemann_contDiffAt hmetric hdet upper upper second first)
  have hcomposition := hcoordinate.contMDiffAt.comp point
    ((contMDiffOn_chart (I := 𝓡 2) (x := point)).contMDiffAt
      ((chartAt SurfacePoint point).open_source.mem_nhds hsource))
  apply hcomposition.congr_of_eventuallyEq
  filter_upwards [(chartAt SurfacePoint point).open_source.mem_nhds hsource] with other hother
  have h := surface.gaussCurvature_eq_coordinates data point ((chartAt SurfacePoint point).map_source hother)
  have hinverse : (chartAt SurfacePoint point).symm ((chartAt SurfacePoint point) other) = other :=
    (chartAt SurfacePoint point).left_inv hother
  rw [hinverse] at h
  simpa only [Function.comp_apply] using h

end

end JSPPenrose.EmbeddedSurface
