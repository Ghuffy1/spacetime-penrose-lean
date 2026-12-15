module

public import JSPPenrose.InverseMetric
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
Coordinate constraint densities depend smoothly on jointly smooth
metric and tensor families wherever the metric is nonsingular.
Spatial differentiation retains the external parameter.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ParametricConstraints

noncomputable section

open Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem partial_contDiffAt {function : P → SpatialPoint → ℝ} {point : P × SpatialPoint}
    (hfunction : ContDiffAt ℝ ∞ (Function.uncurry function) point) (index : SpatialIndex) :
    ContDiffAt ℝ ∞
      (fun pair : P × SpatialPoint => partialDerivative index (function pair.1) pair.2) point := by
  have hparametric : ContDiffAt ℝ ∞
      (fun pair : (P × SpatialPoint) × SpatialPoint => function pair.1.1 pair.2) (point, point.2) :=
    hfunction.comp (point, point.2) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
  exact (hparametric.fderiv (m := ∞) contDiffAt_snd (by simp)).clm_apply contDiffAt_const

theorem tensorDet_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {metric : E → CovariantTensor} {point : E}
    (hmetric : ∀ first second, ContDiffAt ℝ ∞ (fun other => metric other first second) point) :
    ContDiffAt ℝ ∞ (fun other => (metric other).det) point := by
  classical
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun permutation _ =>
    contDiffAt_const.mul (contDiffAt_prod fun index _ => hmetric (permutation index) index)

theorem tensorAdjugateEntry_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {metric : E → CovariantTensor} {point : E}
    (hmetric : ∀ first second, ContDiffAt ℝ ∞ (fun other => metric other first second) point)
    (first second : SpatialIndex) :
    ContDiffAt ℝ ∞ (fun other => (metric other).adjugate first second) point := by
  simp only [Matrix.adjugate_apply]
  apply tensorDet_contDiffAt
    (metric := fun other => (metric other).updateRow second (Pi.single first (1 : ℝ)))
  intro row column
  by_cases hrow : row = second
  · subst row
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simpa only [Matrix.updateRow_ne hrow] using hmetric row column

theorem tensorInverseEntry_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {metric : E → CovariantTensor} {point : E}
    (hmetric : ∀ first second, ContDiffAt ℝ ∞ (fun other => metric other first second) point)
    (hdet : (metric point).det ≠ 0) (first second : SpatialIndex) :
    ContDiffAt ℝ ∞ (fun other => (metric other)⁻¹ first second) point := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact ((tensorDet_contDiffAt hmetric).inv hdet).mul
    (tensorAdjugateEntry_contDiffAt hmetric first second)

variable {metric tensor : P → TensorField} {point : P × SpatialPoint}

theorem christoffel_contDiffAt
    (hmetric : ContDiffAt ℝ ∞ (Function.uncurry metric) point)
    (hdet : (metric point.1 point.2).det ≠ 0) (upper first second : SpatialIndex) :
    ContDiffAt ℝ ∞
      (fun pair : P × SpatialPoint => coordinateChristoffel (metric pair.1) pair.2 upper first second)
      point := by
  have hentry (row column : SpatialIndex) :
      ContDiffAt ℝ ∞ (fun pair : P × SpatialPoint => metric pair.1 pair.2 row column) point :=
    (tensorEntryMap row column).contDiff.contDiffAt.comp point hmetric
  have hpartial (direction row column : SpatialIndex) := partial_contDiffAt
    (function := fun parameter coordinate => metric parameter coordinate row column)
    (point := point) (hentry row column) direction
  unfold coordinateChristoffel
  exact (ContDiffAt.sum fun lower _ =>
    (tensorInverseEntry_contDiffAt hentry hdet upper lower).mul
      (((hpartial first lower second).add (hpartial second first lower)).sub
        (hpartial lower first second))).div_const 2

theorem ricci_contDiffAt
    (hmetric : ContDiffAt ℝ ∞ (Function.uncurry metric) point)
    (hdet : (metric point.1 point.2).det ≠ 0) (first second : SpatialIndex) :
    ContDiffAt ℝ ∞
      (fun pair : P × SpatialPoint => coordinateRicci (metric pair.1) pair.2 first second) point := by
  have hconnection (upper row column : SpatialIndex) := christoffel_contDiffAt hmetric hdet upper row column
  have hpartial (direction upper row column : SpatialIndex) :=
    partial_contDiffAt
      (function := fun parameter coordinate => coordinateChristoffel (metric parameter) coordinate upper row column)
      (point := point) (hconnection upper row column) direction
  unfold coordinateRicci
  exact (ContDiffAt.sum fun upper _ =>
    (hpartial upper upper first second).sub (hpartial second upper first upper)).add
      (ContDiffAt.sum fun upper _ => ContDiffAt.sum fun middle _ =>
        ((hconnection upper upper middle).mul (hconnection middle first second)).sub
          ((hconnection upper second middle).mul (hconnection middle first upper)))

theorem scalarCurvature_contDiffAt
    (hmetric : ContDiffAt ℝ ∞ (Function.uncurry metric) point)
    (hdet : (metric point.1 point.2).det ≠ 0) :
    ContDiffAt ℝ ∞
      (fun pair : P × SpatialPoint => coordinateScalarCurvature (metric pair.1) pair.2) point := by
  have hentry (row column : SpatialIndex) :
      ContDiffAt ℝ ∞ (fun pair : P × SpatialPoint => metric pair.1 pair.2 row column) point :=
    (tensorEntryMap row column).contDiff.contDiffAt.comp point hmetric
  unfold coordinateScalarCurvature
  exact ContDiffAt.sum fun first _ => ContDiffAt.sum fun second _ =>
    (tensorInverseEntry_contDiffAt hentry hdet first second).mul
      (ricci_contDiffAt hmetric hdet first second)

theorem tensorTrace_contDiffAt
    (hmetric : ContDiffAt ℝ ∞ (Function.uncurry metric) point)
    (htensor : ContDiffAt ℝ ∞ (Function.uncurry tensor) point)
    (hdet : (metric point.1 point.2).det ≠ 0) :
    ContDiffAt ℝ ∞
      (fun pair : P × SpatialPoint => tensorTrace (metric pair.1) (tensor pair.1) pair.2) point := by
  have hentry (row column : SpatialIndex) :
      ContDiffAt ℝ ∞ (fun pair : P × SpatialPoint => metric pair.1 pair.2 row column) point :=
    (tensorEntryMap row column).contDiff.contDiffAt.comp point hmetric
  unfold tensorTrace
  exact ContDiffAt.sum fun first _ => ContDiffAt.sum fun second _ =>
    (tensorInverseEntry_contDiffAt hentry hdet first second).mul
      ((tensorEntryMap first second).contDiff.contDiffAt.comp point htensor)

theorem tensorNormSq_contDiffAt
    (hmetric : ContDiffAt ℝ ∞ (Function.uncurry metric) point)
    (htensor : ContDiffAt ℝ ∞ (Function.uncurry tensor) point)
    (hdet : (metric point.1 point.2).det ≠ 0) :
    ContDiffAt ℝ ∞
      (fun pair : P × SpatialPoint => tensorNormSq (metric pair.1) (tensor pair.1) pair.2) point := by
  have hentry (row column : SpatialIndex) :
      ContDiffAt ℝ ∞ (fun pair : P × SpatialPoint => metric pair.1 pair.2 row column) point :=
    (tensorEntryMap row column).contDiff.contDiffAt.comp point hmetric
  have hinverse (row column : SpatialIndex) := tensorInverseEntry_contDiffAt hentry hdet row column
  have hvalue (row column : SpatialIndex) :=
    (tensorEntryMap row column).contDiff.contDiffAt.comp point htensor
  unfold tensorNormSq
  exact ContDiffAt.sum fun first _ => ContDiffAt.sum fun second _ =>
    ContDiffAt.sum fun third _ => ContDiffAt.sum fun fourth _ =>
      (((hinverse first third).mul (hinverse second fourth)).mul (hvalue first second)).mul
        (hvalue third fourth)

theorem energyDensity_contDiffAt
    (hmetric : ContDiffAt ℝ ∞ (Function.uncurry metric) point)
    (htensor : ContDiffAt ℝ ∞ (Function.uncurry tensor) point)
    (hdet : (metric point.1 point.2).det ≠ 0) :
    ContDiffAt ℝ ∞
      (fun pair : P × SpatialPoint => energyDensity (metric pair.1) (tensor pair.1) pair.2) point :=
  (((scalarCurvature_contDiffAt hmetric hdet).add
    ((tensorTrace_contDiffAt hmetric htensor hdet).pow 2)).sub
      (tensorNormSq_contDiffAt hmetric htensor hdet)).div_const 2

theorem momentumDensity_contDiffAt
    (hmetric : ContDiffAt ℝ ∞ (Function.uncurry metric) point)
    (htensor : ContDiffAt ℝ ∞ (Function.uncurry tensor) point)
    (hdet : (metric point.1 point.2).det ≠ 0) (index : SpatialIndex) :
    ContDiffAt ℝ ∞
      (fun pair : P × SpatialPoint => momentumDensity (metric pair.1) (tensor pair.1) pair.2 index) point := by
  have hentry (row column : SpatialIndex) :
      ContDiffAt ℝ ∞ (fun pair : P × SpatialPoint => metric pair.1 pair.2 row column) point :=
    (tensorEntryMap row column).contDiff.contDiffAt.comp point hmetric
  have hinverse (row column : SpatialIndex) := tensorInverseEntry_contDiffAt hentry hdet row column
  have hvalue (row column : SpatialIndex) :=
    (tensorEntryMap row column).contDiff.contDiffAt.comp point htensor
  have hpartial (direction row column : SpatialIndex) := partial_contDiffAt
    (function := fun parameter coordinate => tensor parameter coordinate row column)
    (point := point) (hvalue row column) direction
  have hconnection (upper row column : SpatialIndex) := christoffel_contDiffAt hmetric hdet upper row column
  have htrace := partial_contDiffAt
    (function := fun parameter coordinate => tensorTrace (metric parameter) (tensor parameter) coordinate)
    (point := point) (tensorTrace_contDiffAt hmetric htensor hdet) index
  unfold momentumDensity tensorDivergence
  exact (ContDiffAt.sum fun first _ => ContDiffAt.sum fun second _ =>
    (hinverse first second).mul (((hpartial first second index).sub
      (ContDiffAt.sum fun upper _ => (hconnection upper first second).mul (hvalue upper index))).sub
        (ContDiffAt.sum fun upper _ => (hconnection upper first index).mul (hvalue second upper)))).sub htrace

theorem momentumNormSq_contDiffAt
    (hmetric : ContDiffAt ℝ ∞ (Function.uncurry metric) point)
    (htensor : ContDiffAt ℝ ∞ (Function.uncurry tensor) point)
    (hdet : (metric point.1 point.2).det ≠ 0) :
    ContDiffAt ℝ ∞
      (fun pair : P × SpatialPoint => momentumNormSq (metric pair.1) (tensor pair.1) pair.2) point := by
  have hentry (row column : SpatialIndex) :
      ContDiffAt ℝ ∞ (fun pair : P × SpatialPoint => metric pair.1 pair.2 row column) point :=
    (tensorEntryMap row column).contDiff.contDiffAt.comp point hmetric
  unfold momentumNormSq
  exact ContDiffAt.sum fun first _ => ContDiffAt.sum fun second _ =>
    ((tensorInverseEntry_contDiffAt hentry hdet first second).mul
      (momentumDensity_contDiffAt hmetric htensor hdet first)).mul
        (momentumDensity_contDiffAt hmetric htensor hdet second)

end

end JSPPenrose.ParametricConstraints
