module

public import JSPPenrose.HessianMomentumCommutation
public import Mathlib.Tactic.NoncommRing

/-!
The coordinate curvature of a C2 metric is skew with respect to that
metric. The proof differentiates the actual metric compatibility identity.
-/

@[expose] public section

set_option maxHeartbeats 2800000

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

private theorem metric_compatibility_of_det_ne_zero
    (metric : TensorField) {point : SpatialPoint} (hdet : (metric point).det ≠ 0)
    (hsymmetric : ∀ first second, (fun other => metric other first second) =
      (fun other => metric other second first)) (direction : SpatialIndex) :
    tensorPartialDerivative direction metric point =
      (coordinateConnectionMatrix metric point direction)ᵀ * metric point +
        metric point * coordinateConnectionMatrix metric point direction := by
  have hmetric : (metric point).IsSymm := by
    apply Matrix.IsSymm.ext
    intro row column
    exact congrFun (hsymmetric column row) point
  have hfirst (index : SpatialIndex) : (tensorPartialDerivative index metric point).IsSymm := by
    apply Matrix.IsSymm.ext
    intro row column
    exact congrArg (fun field : SpatialPoint → ℝ => partialDerivative index field point)
      (hsymmetric column row)
  ext first second
  have h := CollarCoordinates.metricChristoffelJet_compatibility (metric point)
    (fun index => tensorPartialDerivative index metric point) hmetric hdet hfirst
    direction first second
  change partialDerivative direction (fun other => metric other first second) point -
      (∑ output, coordinateChristoffel metric point output direction first * metric point output second) -
      (∑ output, coordinateChristoffel metric point output direction second * metric point first output) = 0 at h
  have hvalue : partialDerivative direction (fun other => metric other first second) point =
      (∑ output, coordinateChristoffel metric point output direction first * metric point output second) +
      ∑ output, coordinateChristoffel metric point output direction second * metric point first output := by
    linarith only [h]
  simpa only [tensorPartialDerivative, coordinateConnectionMatrix, Matrix.add_apply,
    Matrix.mul_apply, Matrix.transpose_apply, mul_comm] using! hvalue

private theorem tensorPartialDerivative_add
    (first second : TensorField) {point : SpatialPoint}
    (hfirst : DifferentiableAt ℝ first point) (hsecond : DifferentiableAt ℝ second point)
    (direction : SpatialIndex) :
    tensorPartialDerivative direction (fun other => first other + second other) point =
      tensorPartialDerivative direction first point + tensorPartialDerivative direction second point := by
  ext row column
  have hf : DifferentiableAt ℝ (fun other => first other row column) point :=
    (tensorEntryMap row column).differentiableAt.comp point hfirst
  have hg : DifferentiableAt ℝ (fun other => second other row column) point :=
    (tensorEntryMap row column).differentiableAt.comp point hsecond
  change partialDerivative direction (fun other => first other row column + second other row column) point =
    partialDerivative direction (fun other => first other row column) point +
      partialDerivative direction (fun other => second other row column) point
  unfold partialDerivative
  rw [fderiv_fun_add hf hg]
  rfl

private theorem tensorPartialDerivative_transpose
    (field : TensorField) (point : SpatialPoint) (direction : SpatialIndex) :
    tensorPartialDerivative direction (fun other => (field other)ᵀ) point =
      (tensorPartialDerivative direction field point)ᵀ := rfl

private theorem matrix_mul_differentiableAt
    (first second : TensorField) {point : SpatialPoint}
    (hfirst : DifferentiableAt ℝ first point) (hsecond : DifferentiableAt ℝ second point) :
    DifferentiableAt ℝ (fun other => first other * second other) point := by
  apply differentiableAt_pi.mpr
  intro row
  apply differentiableAt_pi.mpr
  intro column
  apply DifferentiableAt.fun_sum (A := fun index other => first other row index * second other index column)
    (u := Finset.univ)
  intro index _
  exact ((tensorEntryMap row index).differentiableAt.comp point hfirst).mul
    ((tensorEntryMap index column).differentiableAt.comp point hsecond)

theorem coordinateRiemann_metric_skew
    (metric : TensorField) {point : SpatialPoint}
    (hmetric : ContDiffAt ℝ 2 metric point) (hpositive : (metric point).PosDef)
    (hsymmetric : ∀ row column, (fun other => metric other row column) =
      (fun other => metric other column row))
    (first second row column : SpatialIndex) :
    (∑ output, coordinateRiemannComponent metric point output first second row *
        metric point output column) +
      (∑ output, metric point row output *
        coordinateRiemannComponent metric point output first second column) = 0 := by
  let connection : SpatialIndex → TensorField := fun direction other =>
    coordinateConnectionMatrix metric other direction
  have hdet := hpositive.det_pos.ne'
  have hmetricOne : ContDiffAt ℝ 1 metric point := hmetric.of_le (by norm_num)
  have hconnection (direction : SpatialIndex) : ContDiffAt ℝ 1 (connection direction) point := by
    apply contDiffAt_pi.mpr
    intro output
    apply contDiffAt_pi.mpr
    intro index
    exact contDiffAt_coordinateChristoffel_order 1 hmetric hdet output direction index
  have htranspose (direction : SpatialIndex) :
      ContDiffAt ℝ 1 (fun other => (connection direction other)ᵀ) point := by
    apply contDiffAt_pi.mpr
    intro output
    apply contDiffAt_pi.mpr
    intro index
    exact contDiffAt_coordinateChristoffel_order 1 hmetric hdet index direction output
  have hpartial (direction : SpatialIndex) :
      ContDiffAt ℝ 1 (tensorPartialDerivative direction metric) point := by
    apply contDiffAt_pi.mpr
    intro output
    apply contDiffAt_pi.mpr
    intro index
    exact (((tensorEntryMap output index).contDiff.contDiffAt.comp point hmetric).fderiv_right
      (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := spatialDirection direction))
  have hdetNear : ∀ᶠ other in 𝓝 point, (metric other).det ≠ 0 :=
    (contDiffAt_tensor_det_order 2 (fun output index =>
      (tensorEntryMap output index).contDiff.contDiffAt.comp point hmetric)).continuousAt.eventually
        (isOpen_compl_singleton.mem_nhds hdet)
  have hcompatibility (direction : SpatialIndex) :
      tensorPartialDerivative direction metric =ᶠ[𝓝 point]
        (fun other => (connection direction other)ᵀ * metric other +
          metric other * connection direction other) :=
    hdetNear.mono fun other hother => metric_compatibility_of_det_ne_zero metric hother hsymmetric direction
  have hdifferentiated (outer inner : SpatialIndex) :
      tensorPartialDerivative outer (tensorPartialDerivative inner metric) point =
        (tensorPartialDerivative outer (connection inner) point)ᵀ * metric point +
          (connection inner point)ᵀ * tensorPartialDerivative outer metric point +
          (tensorPartialDerivative outer metric point * connection inner point +
            metric point * tensorPartialDerivative outer (connection inner) point) := by
    have hleft := (htranspose inner).differentiableAt one_ne_zero
    have hright := (hconnection inner).differentiableAt one_ne_zero
    have hg := hmetricOne.differentiableAt one_ne_zero
    have hfirstProduct := matrix_mul_differentiableAt _ _ hleft hg
    have hsecondProduct := matrix_mul_differentiableAt _ _ hg hright
    have hsum := hfirstProduct.fun_add hsecondProduct
    have h := congrArg (fun derivative : SpatialPoint →L[ℝ] CovariantTensor =>
      derivative (spatialDirection outer)) (hcompatibility inner).fderiv_eq
    change fderiv ℝ (tensorPartialDerivative inner metric) point (spatialDirection outer) =
      fderiv ℝ (fun other => (connection inner other)ᵀ * metric other +
        metric other * connection inner other) point (spatialDirection outer) at h
    rw [← tensorPartialDerivative_eq_fderiv ((hpartial inner).differentiableAt one_ne_zero),
      ← tensorPartialDerivative_eq_fderiv hsum,
      tensorPartialDerivative_add _ _ hfirstProduct hsecondProduct,
      tensorPartialDerivative_mul hleft hg, tensorPartialDerivative_mul hg hright,
      tensorPartialDerivative_transpose] at h
    exact h
  have hswap : tensorPartialDerivative first (tensorPartialDerivative second metric) point =
      tensorPartialDerivative second (tensorPartialDerivative first metric) point := by
    ext output index
    have hentry : ContDiffAt ℝ 2 (fun other => metric other output index) point :=
      (tensorEntryMap output index).contDiff.contDiffAt.comp point hmetric
    change partialDerivative first (partialDerivative second (fun other => metric other output index)) point =
      partialDerivative second (partialDerivative first (fun other => metric other output index)) point
    rw [Elliptic.secondPartial_eq_fderiv_fderiv hentry,
      Elliptic.secondPartial_eq_fderiv_fderiv hentry]
    exact hentry.isSymmSndFDerivAt (by norm_num) _ _
  have hcommute := (hdifferentiated first second).symm.trans
    (hswap.trans (hdifferentiated second first))
  rw [(hcompatibility first).eq_of_nhds, (hcompatibility second).eq_of_nhds] at hcommute
  let curvature : CovariantTensor :=
    tensorPartialDerivative first (connection second) point -
      tensorPartialDerivative second (connection first) point +
      connection first point * connection second point - connection second point * connection first point
  have hskew : curvatureᵀ * metric point + metric point * curvature = 0 := by
    calc
      _ = ((tensorPartialDerivative first (connection second) point)ᵀ * metric point +
          (connection second point)ᵀ *
            ((connection first point)ᵀ * metric point + metric point * connection first point) +
          (((connection first point)ᵀ * metric point + metric point * connection first point) *
            connection second point + metric point * tensorPartialDerivative first (connection second) point)) -
        ((tensorPartialDerivative second (connection first) point)ᵀ * metric point +
          (connection first point)ᵀ *
            ((connection second point)ᵀ * metric point + metric point * connection second point) +
          (((connection second point)ᵀ * metric point + metric point * connection second point) *
            connection first point + metric point * tensorPartialDerivative second (connection first) point)) := by
        dsimp only [curvature]
        simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul]
        noncomm_ring
      _ = 0 := sub_eq_zero.mpr hcommute
  have hcurvature (output index : SpatialIndex) :
      curvature output index = coordinateRiemannComponent metric point output first second index := by
    dsimp only [curvature, connection, coordinateConnectionMatrix]
    simp only [tensorPartialDerivative, coordinateConnectionMatrix, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      coordinateRiemannComponent, Finset.sum_sub_distrib, mul_comm]
    ring
  have hentry := congrArg (fun value : CovariantTensor => value row column) hskew
  simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.zero_apply, hcurvature] using hentry

end

end JSPPenrose
