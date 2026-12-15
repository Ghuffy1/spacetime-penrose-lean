module

public import JSPPenrose.WarpedGraphShift
public import JSPPenrose.FiniteCoordinateMetricRegularity
public import JSPPenrose.FullMetricMomentum
public import Mathlib.Tactic.Ring

/-!
The tensor-vector divergence product rule in the original coordinate metric.
The vector derivative is tied to its lowered covector through actual metric
compatibility, allowing the proved warped shift identity to be contracted.
-/

@[expose] public section

namespace JSPPenrose.WarpedGraph

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

def vectorDerivative (base : TensorField) (vector : SpatialPoint → SpatialIndex → ℝ)
    (point : SpatialPoint) (direction output : SpatialIndex) : ℝ :=
  partialDerivative direction (fun other => vector other output) point +
    ∑ index, coordinateChristoffel base point output direction index * vector point index

def covectorDivergence (base : TensorField) (covector : SpatialPoint → SpatialIndex → ℝ)
    (point : SpatialPoint) : ℝ :=
  ∑ first, ∑ second, (base point)⁻¹ first second *
    covectorDerivative base covector point first second

def tensorVectorCovector (tensor : TensorField) (vector : SpatialPoint → SpatialIndex → ℝ)
    (point : SpatialPoint) (index : SpatialIndex) : ℝ :=
  ∑ output, tensor point index output * vector point output

def shiftVector (base : TensorField) (lapse function : SpatialPoint → ℝ)
    (point : SpatialPoint) : SpatialIndex → ℝ :=
  lapse point ^ 2 • coordinateGradient base function point

private theorem tensorVector_derivative
    (base tensor : TensorField) (vector : SpatialPoint → SpatialIndex → ℝ)
    {point : SpatialPoint}
    (htensor : ∀ first second, DifferentiableAt ℝ (fun other => tensor other first second) point)
    (hvector : ∀ output, DifferentiableAt ℝ (fun other => vector other output) point)
    (direction index : SpatialIndex) :
    covectorDerivative base (tensorVectorCovector tensor vector) point direction index =
      (∑ output,
        (partialDerivative direction (fun other => tensor other index output) point -
          (∑ contracted, coordinateChristoffel base point contracted direction index *
            tensor point contracted output) -
          (∑ contracted, coordinateChristoffel base point contracted direction output *
            tensor point index contracted)) * vector point output) +
      ∑ output, tensor point index output * vectorDerivative base vector point direction output := by
  have hterms (output : SpatialIndex) : DifferentiableAt ℝ
      (fun other => tensor other index output * vector other output) point :=
    (htensor index output).mul (hvector output)
  have hfirst :
      (∑ contracted, ∑ output, coordinateChristoffel base point contracted direction index *
        (tensor point contracted output * vector point output)) =
      ∑ output, ∑ contracted, coordinateChristoffel base point contracted direction index *
        tensor point contracted output * vector point output := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro output _
    apply Finset.sum_congr rfl
    intro contracted _
    ring
  have hcancel :
      (∑ output, ∑ contracted, coordinateChristoffel base point contracted direction output *
        tensor point index contracted * vector point output) =
      ∑ output, ∑ contracted, tensor point index output *
        (coordinateChristoffel base point output direction contracted * vector point contracted) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro output _
    apply Finset.sum_congr rfl
    intro contracted _
    ring
  unfold covectorDerivative tensorVectorCovector
  rw [partialDerivative_sum Finset.univ (fun output _ => hterms output) direction]
  simp_rw [partialDerivative_mul (htensor index _) (hvector _)]
  unfold vectorDerivative
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sub_mul,
    mul_add, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  simp only [mul_assoc] at hfirst hcancel
  rw [hfirst, ← hcancel]
  ring

theorem covectorDivergence_tensorVector
    (base tensor : TensorField) (vector : SpatialPoint → SpatialIndex → ℝ)
    {point : SpatialPoint}
    (htensor : ∀ first second, DifferentiableAt ℝ (fun other => tensor other first second) point)
    (hvector : ∀ output, DifferentiableAt ℝ (fun other => vector other output) point) :
    covectorDivergence base (tensorVectorCovector tensor vector) point =
      (∑ output, tensorDivergence base tensor point output * vector point output) +
        ∑ first, ∑ second, ∑ output, (base point)⁻¹ first second *
          tensor point second output * vectorDerivative base vector point first output := by
  unfold covectorDivergence
  simp_rw [tensorVector_derivative base tensor vector htensor hvector]
  simp only [mul_add, Finset.sum_add_distrib]
  apply congrArg₂ (fun first second : ℝ => first + second)
  · let derivative := fun first second output =>
      partialDerivative first (fun other => tensor other second output) point -
        (∑ contracted, coordinateChristoffel base point contracted first second *
          tensor point contracted output) -
        (∑ contracted, coordinateChristoffel base point contracted first output *
          tensor point second contracted)
    change (∑ first, ∑ second, (base point)⁻¹ first second *
      ∑ output, derivative first second output * vector point output) = _
    simp only [Finset.mul_sum]
    calc
      _ = ∑ first, ∑ output, ∑ second,
          (base point)⁻¹ first second * (derivative first second output * vector point output) := by
        apply Finset.sum_congr rfl
        intro first _
        rw [Finset.sum_comm]
      _ = ∑ output, ∑ first, ∑ second,
          (base point)⁻¹ first second * (derivative first second output * vector point output) :=
        Finset.sum_comm
      _ = _ := by
        simp only [tensorDivergence, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro output _
        apply Finset.sum_congr rfl
        intro first _
        apply Finset.sum_congr rfl
        intro second _
        change (base point)⁻¹ first second *
          (derivative first second output * vector point output) =
          ((base point)⁻¹ first second * derivative first second output) * vector point output
        ring
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro second _
    apply Finset.sum_congr rfl
    intro output _
    ring

private theorem metric_compatibility
    (base : TensorField) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first))
    (direction first second : SpatialIndex) :
    partialDerivative direction (fun other => base other first second) point =
      (∑ output, coordinateChristoffel base point output direction first * base point output second) +
        ∑ output, coordinateChristoffel base point output direction second * base point first output := by
  have hfirst (index : SpatialIndex) : (tensorPartialDerivative index base point).IsSymm := by
    apply Matrix.IsSymm.ext
    intro row column
    exact congrArg (fun field : SpatialPoint → ℝ => partialDerivative index field point)
      (hsymmetric column row)
  have h := CollarCoordinates.metricChristoffelJet_compatibility (base point)
    (fun index => tensorPartialDerivative index base point) hpositive.isHermitian.isSymm
    hpositive.det_pos.ne' hfirst direction first second
  change partialDerivative direction (fun other => base other first second) point -
      (∑ output, coordinateChristoffel base point output direction first * base point output second) -
      (∑ output, coordinateChristoffel base point output direction second * base point first output) = 0 at h
  linarith only [h]

theorem covectorDerivative_loweredVector
    (base : TensorField) (vector : SpatialPoint → SpatialIndex → ℝ)
    {point : SpatialPoint} (hpositive : (base point).PosDef)
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first))
    (hbase : ∀ first second, DifferentiableAt ℝ (fun other => base other first second) point)
    (hvector : ∀ output, DifferentiableAt ℝ (fun other => vector other output) point)
    (direction index : SpatialIndex) :
    covectorDerivative base (tensorVectorCovector base vector) point direction index =
      ∑ output, base point index output * vectorDerivative base vector point direction output := by
  rw [tensorVector_derivative base base vector hbase hvector]
  have hzero (output : SpatialIndex) :
      partialDerivative direction (fun other => base other index output) point -
        (∑ contracted, coordinateChristoffel base point contracted direction index *
          base point contracted output) -
        (∑ contracted, coordinateChristoffel base point contracted direction output *
          base point index contracted) = 0 := by
    rw [metric_compatibility base hpositive hsymmetric]
    ring
  simp only [hzero, zero_mul, Finset.sum_const_zero, zero_add]

private theorem lowered_shift_eventually
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ 1 base point) (hpositive : (base point).PosDef) :
    tensorVectorCovector base (shiftVector base lapse function) =ᶠ[𝓝 point]
      shiftCovector lapse function := by
  have hdet : (base point).det ≠ 0 := hpositive.det_pos.ne'
  have hdetNear := (contDiffAt_tensor_det_order 1 (fun row column =>
    (tensorEntryMap row column).contDiff.contDiffAt.comp point hbase)).continuousAt.eventually_ne hdet
  filter_upwards [hdetNear] with other hother
  change (base other).det ≠ 0 at hother
  funext index
  change (base other *ᵥ
    (lapse other ^ 2 • ((base other)⁻¹ *ᵥ
      (fun output => partialDerivative output function other)))) index = _
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hother), Matrix.one_mulVec]
  rfl

theorem lowered_shift_derivative
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ 1 base point) (hpositive : (base point).PosDef)
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first))
    (hlapse : ContDiffAt ℝ 1 lapse point) (hfunction : ContDiffAt ℝ 2 function point)
    (direction index : SpatialIndex) :
    (∑ output, base point index output *
        vectorDerivative base (shiftVector base lapse function) point direction output) =
      covectorDerivative base (shiftCovector lapse function) point direction index := by
  have hvector : ContDiffAt ℝ 1 (shiftVector base lapse function) point :=
    (hlapse.pow 2).smul (contDiffAt_coordinateGradient_order 1 hbase hfunction hpositive.det_pos.ne')
  rw [← covectorDerivative_loweredVector base (shiftVector base lapse function)
    hpositive hsymmetric
    (fun row column => ((contDiffAt_pi.mp (contDiffAt_pi.mp hbase row)) column).differentiableAt one_ne_zero)
    (fun output => (contDiffAt_pi.mp hvector output).differentiableAt one_ne_zero)]
  have hsame := lowered_shift_eventually base lapse function hbase hpositive
  have hentry : (fun other => tensorVectorCovector base (shiftVector base lapse function) other index) =ᶠ[𝓝 point] (fun other => shiftCovector lapse function other index) := hsame.mono (fun other hother => congrFun hother index)
  have hderivative := congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ =>
    derivative (spatialDirection direction)) hentry.fderiv_eq
  have hvalue (output : SpatialIndex) := congrFun hsame.self_of_nhds output
  unfold covectorDerivative
  change partialDerivative direction
      (fun other => tensorVectorCovector base (shiftVector base lapse function) other index) point - _ = _
  rw [show partialDerivative direction
      (fun other => tensorVectorCovector base (shiftVector base lapse function) other index) point =
      partialDerivative direction (fun other => shiftCovector lapse function other index) point
        from hderivative]
  simp only [hvalue]

theorem raised_shift_derivative
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ 1 base point) (hpositive : (base point).PosDef)
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first))
    (hlapse : ContDiffAt ℝ 1 lapse point) (hfunction : ContDiffAt ℝ 2 function point)
    (direction output : SpatialIndex) :
    vectorDerivative base (shiftVector base lapse function) point direction output =
      ∑ index, (base point)⁻¹ output index *
        covectorDerivative base (shiftCovector lapse function) point direction index := by
  have hlowered : base point *ᵥ
      (fun index => vectorDerivative base (shiftVector base lapse function) point direction index) =
      (fun index => covectorDerivative base (shiftCovector lapse function) point direction index) := by
    funext index
    exact lowered_shift_derivative base lapse function hbase hpositive hsymmetric hlapse hfunction
      direction index
  have hraised := congrArg (fun vector : SpatialIndex → ℝ => (base point)⁻¹ *ᵥ vector) hlowered
  rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hpositive.isUnit),
    Matrix.one_mulVec] at hraised
  exact congrFun hraised output

theorem tensor_shift_derivative_contraction
    (base tensor : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ 1 base point) (hpositive : (base point).PosDef)
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first))
    (htensor : (tensor point).IsSymm)
    (hlapse : ContDiffAt ℝ 1 lapse point) (hfunction : ContDiffAt ℝ 2 function point) :
    (∑ first, ∑ second, ∑ output, (base point)⁻¹ first second * tensor point second output *
        vectorDerivative base (shiftVector base lapse function) point first output) =
      -lapseWeight base lapse function point *
        ∑ first, ∑ second, ∑ row, ∑ column,
          (base point)⁻¹ first row * (base point)⁻¹ second column *
            tensor point first second * auxiliaryTensor base lapse function point row column := by
  let inverse := (base point)⁻¹
  let derivative := covectorDerivative base (shiftCovector lapse function) point
  let coefficient : CovariantTensor := inverse * tensor point * inverse
  have hinverse := hpositive.inv.isHermitian.isSymm
  have hcoefficient : coefficient.IsSymm := by
    change (inverse * tensor point * inverse)ᵀ = inverse * tensor point * inverse
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hinverse.eq, htensor.eq]
    exact (Matrix.mul_assoc _ _ _).symm
  have hexpand :
      (∑ first, ∑ second, ∑ output, (base point)⁻¹ first second * tensor point second output *
          vectorDerivative base (shiftVector base lapse function) point first output) =
        ∑ first, ∑ index, coefficient first index * derivative first index := by
    simp_rw [raised_shift_derivative base lapse function hbase hpositive hsymmetric hlapse hfunction,
      Finset.mul_sum]
    change (∑ first, ∑ second, ∑ output, ∑ index,
      inverse first second * tensor point second output *
        (inverse output index * derivative first index)) = _
    apply Finset.sum_congr rfl
    intro first _
    calc
      _ = ∑ output, ∑ index, ∑ second,
          inverse first second * tensor point second output *
            (inverse output index * derivative first index) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro output _
        rw [Finset.sum_comm]
      _ = ∑ index, ∑ output, ∑ second,
          inverse first second * tensor point second output *
            (inverse output index * derivative first index) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro index _
        simp only [coefficient, Matrix.mul_apply, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro output _
        apply Finset.sum_congr rfl
        intro second _
        ring
  have htranspose : (∑ first, ∑ index, coefficient first index * derivative first index) =
      ∑ first, ∑ index, coefficient first index * derivative index first := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro index _
    rw [hcoefficient.apply first index]
  have hsym : (∑ first, ∑ index, coefficient first index * derivative first index) =
      ∑ first, ∑ index, coefficient first index *
        ((derivative first index + derivative index first) / 2) := by
    have hexpandRight : (∑ first, ∑ index, coefficient first index *
        ((derivative first index + derivative index first) / 2)) =
        ((∑ first, ∑ index, coefficient first index * derivative first index) +
          ∑ first, ∑ index, coefficient first index * derivative index first) / 2 := by
      simp only [← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [hexpandRight, ← htranspose]
    ring
  rw [hexpand, hsym]
  have hshift (first index : SpatialIndex) :
      (derivative first index + derivative index first) / 2 =
        -lapseWeight base lapse function point * auxiliaryTensor base lapse function point first index :=
    symmetric_covectorDerivative_shiftCovector base lapse function hpositive hsymmetric
      (hlapse.differentiableAt one_ne_zero) hfunction first index
  simp_rw [hshift]
  have hfactor : (∑ first, ∑ index, coefficient first index *
      (-lapseWeight base lapse function point * auxiliaryTensor base lapse function point first index)) =
      -lapseWeight base lapse function point *
        ∑ first, ∑ index, coefficient first index * auxiliaryTensor base lapse function point first index := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro index _
    ring
  rw [hfactor]
  congr 1
  change (∑ row, ∑ column, (inverse * tensor point * inverse) row column *
    auxiliaryTensor base lapse function point row column) = _
  simp only [Matrix.mul_apply, Finset.sum_mul]
  calc
    _ = ∑ row, ∑ second, ∑ first, ∑ column,
        inverse row first * tensor point first second * inverse second column *
          auxiliaryTensor base lapse function point row column := by
      apply Finset.sum_congr rfl
      intro row _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro second _
      rw [Finset.sum_comm]
    _ = ∑ row, ∑ first, ∑ second, ∑ column,
        inverse row first * tensor point first second * inverse second column *
          auxiliaryTensor base lapse function point row column := by
      apply Finset.sum_congr rfl
      intro row _
      rw [Finset.sum_comm]
    _ = ∑ first, ∑ row, ∑ second, ∑ column,
        inverse row first * tensor point first second * inverse second column *
          auxiliaryTensor base lapse function point row column := Finset.sum_comm
    _ = ∑ first, ∑ second, ∑ row, ∑ column,
        inverse row first * tensor point first second * inverse second column *
          auxiliaryTensor base lapse function point row column := by
      apply Finset.sum_congr rfl
      intro first _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro first _
      apply Finset.sum_congr rfl
      intro second _
      apply Finset.sum_congr rfl
      intro row _
      apply Finset.sum_congr rfl
      intro column _
      have hsymInv : inverse row first = inverse first row := hinverse.apply first row
      rw [hsymInv]
      ring

theorem covectorDivergence_tensor_shift
    (base tensor : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ 1 base point) (hpositive : (base point).PosDef)
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first))
    (htensor : ContDiffAt ℝ 1 tensor point) (htensorSymmetric : (tensor point).IsSymm)
    (hlapse : ContDiffAt ℝ 1 lapse point) (hfunction : ContDiffAt ℝ 2 function point) :
    covectorDivergence base
        (tensorVectorCovector tensor (shiftVector base lapse function)) point =
      (∑ output, tensorDivergence base tensor point output *
          shiftVector base lapse function point output) -
        lapseWeight base lapse function point *
          ∑ first, ∑ second, ∑ row, ∑ column,
            (base point)⁻¹ first row * (base point)⁻¹ second column *
              tensor point first second * auxiliaryTensor base lapse function point row column := by
  have hvector : ContDiffAt ℝ 1 (shiftVector base lapse function) point :=
    (hlapse.pow 2).smul (contDiffAt_coordinateGradient_order 1 hbase hfunction hpositive.det_pos.ne')
  rw [covectorDivergence_tensorVector base tensor (shiftVector base lapse function)
    (fun row column => ((contDiffAt_pi.mp (contDiffAt_pi.mp htensor row)) column).differentiableAt one_ne_zero)
    (fun output => (contDiffAt_pi.mp hvector output).differentiableAt one_ne_zero),
    tensor_shift_derivative_contraction base tensor lapse function hbase hpositive hsymmetric
      htensorSymmetric hlapse hfunction]
  ring

end

end JSPPenrose.WarpedGraph
