module

public import JSPPenrose.WarpedGraphDivergenceProduct
public import JSPPenrose.WarpedGraphRegularity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
The actual trace-reversed auxiliary tensor has the original momentum
covector. Its contraction with the shift derivative gives the signed
quadratic term in the weighted graph-curvature identity.
-/

@[expose] public section

namespace JSPPenrose.WarpedGraph

noncomputable section

open Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

def traceReverse (base tensor : TensorField) : TensorField :=
  fun point => tensor point - tensorTrace base tensor point • base point

private theorem tensorTrace_contDiffAt_one (base tensor : TensorField) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ 1 base point) (htensor : ContDiffAt ℝ 1 tensor point)
    (hdet : (base point).det ≠ 0) : ContDiffAt ℝ 1 (tensorTrace base tensor) point := by
  have hinverse := contDiffAt_tensor_inverse_order 1 hbase hdet
  unfold tensorTrace
  apply ContDiffAt.sum
  intro first _
  apply ContDiffAt.sum
  intro second _
  exact ((tensorEntryMap first second).contDiff.contDiffAt.comp point hinverse).mul
    ((tensorEntryMap first second).contDiff.contDiffAt.comp point htensor)

private theorem tensorDivergence_scaled_metric
    (base : TensorField) (scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ 1 base point) (hscalar : ContDiffAt ℝ 1 scalar point)
    (hpositive : (base point).PosDef)
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first)) (index : SpatialIndex) :
    tensorDivergence base (fun other => scalar other • base other) point index =
      partialDerivative index scalar point := by
  rw [CollarCoordinates.tensorDivergence_eq_fullJet]
  have hfirst : (fun direction => tensorPartialDerivative direction
      (fun other => scalar other • base other) point) =
      (fun direction => partialDerivative direction scalar point • base point +
        scalar point • tensorPartialDerivative direction base point) := by
    funext direction row column
    exact partialDerivative_mul (hscalar.differentiableAt one_ne_zero)
      ((tensorEntryMap row column).differentiableAt.comp point
        (hbase.differentiableAt one_ne_zero)) direction
  rw [hfirst]
  apply CollarCoordinates.fullTensorDivergenceJet_scaled_metric _ _ _ _
    hpositive.isHermitian.isSymm hpositive.det_pos.ne' _ index
  intro direction
  apply Matrix.IsSymm.ext
  intro row column
  exact congrArg (fun field : SpatialPoint → ℝ => partialDerivative direction field point)
    (hsymmetric column row)

theorem tensorDivergence_traceReverse
    (base tensor : TensorField) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ 1 base point) (htensor : ContDiffAt ℝ 1 tensor point)
    (hpositive : (base point).PosDef)
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first)) (index : SpatialIndex) :
    tensorDivergence base (traceReverse base tensor) point index =
      momentumDensity base tensor point index := by
  have htrace := tensorTrace_contDiffAt_one base tensor hbase htensor hpositive.det_pos.ne'
  unfold traceReverse momentumDensity
  rw [CollarCoordinates.tensorDivergence_sub_full base tensor
      (fun other => tensorTrace base tensor other • base other) point
      (htensor.differentiableAt one_ne_zero) ((htrace.smul hbase).differentiableAt one_ne_zero),
    tensorDivergence_scaled_metric base (tensorTrace base tensor) hbase htrace hpositive hsymmetric]

private theorem metric_tensor_pairing (base tensor : CovariantTensor) (hpositive : base.PosDef) :
    (∑ first, ∑ second, ∑ row, ∑ column,
      base⁻¹ first row * base⁻¹ second column * base first second * tensor row column) =
      ∑ row, ∑ column, base⁻¹ row column * tensor row column := by
  let inverse := base⁻¹
  have hsym := hpositive.inv.isHermitian.isSymm
  have hcancel (row column : SpatialIndex) :
      (∑ first, ∑ second, inverse first row * inverse second column * base first second) =
        inverse row column := by
    calc
      _ = ∑ first, inverse first row * (∑ second, base first second * inverse second column) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro first _
        apply Finset.sum_congr rfl
        intro second _
        ring
      _ = ∑ first, inverse first row * (1 : CovariantTensor) first column := by
        apply Finset.sum_congr rfl
        intro first _
        rw [show (∑ second, base first second * inverse second column) =
          (1 : CovariantTensor) first column from
            congrArg (fun matrix : CovariantTensor => matrix first column)
              (Matrix.mul_nonsing_inv base ((Matrix.isUnit_iff_isUnit_det _).mp hpositive.isUnit))]
      _ = inverse column row := by simp [Matrix.one_apply]
      _ = inverse row column := hsym.apply row column
  calc
    _ = ∑ row, ∑ column, (∑ first, ∑ second,
        inverse first row * inverse second column * base first second) * tensor row column := by
      simp only [Finset.sum_mul]
      calc
        _ = ∑ first, ∑ row, ∑ second, ∑ column,
            inverse first row * inverse second column * base first second * tensor row column := by
          apply Finset.sum_congr rfl
          intro first _
          rw [Finset.sum_comm]
        _ = ∑ row, ∑ first, ∑ second, ∑ column,
            inverse first row * inverse second column * base first second * tensor row column :=
          Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro row _
          calc
            _ = ∑ first, ∑ column, ∑ second,
                inverse first row * inverse second column * base first second * tensor row column := by
              apply Finset.sum_congr rfl
              intro first _
              rw [Finset.sum_comm]
            _ = _ := Finset.sum_comm
    _ = _ := by simp only [hcancel]; rfl

theorem traceReverse_pairing (base tensor : TensorField) {point : SpatialPoint}
    (hpositive : (base point).PosDef) :
    (∑ first, ∑ second, ∑ row, ∑ column,
      (base point)⁻¹ first row * (base point)⁻¹ second column *
        traceReverse base tensor point first second * tensor point row column) =
      tensorNormSq base tensor point - tensorTrace base tensor point ^ 2 := by
  have hpair := metric_tensor_pairing (base point) (tensor point) hpositive
  have hscaled :
      (∑ first, ∑ second, ∑ row, ∑ column,
        (base point)⁻¹ first row * (base point)⁻¹ second column *
          (tensorTrace base tensor point * base point first second) * tensor point row column) =
        tensorTrace base tensor point *
          (∑ first, ∑ second, ∑ row, ∑ column,
            (base point)⁻¹ first row * (base point)⁻¹ second column *
              base point first second * tensor point row column) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro second _
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro column _
    ring
  simp only [traceReverse, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hscaled, hpair]
  change tensorNormSq base tensor point -
    tensorTrace base tensor point * tensorTrace base tensor point = _
  ring

theorem auxiliaryTensor_contDiffAt_one
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hbase : ContDiffAt ℝ 2 base point) (hlapse : ContDiffAt ℝ 2 lapse point)
    (hfunction : ContDiffAt ℝ 3 function point) :
    ContDiffAt ℝ 1 (auxiliaryTensor base lapse function) point := by
  have hpartial (index : SpatialIndex) : ContDiffAt ℝ 2 (partialDerivative index function) point :=
    (hfunction.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hsecond (first second : SpatialIndex) :
      ContDiffAt ℝ 1 (partialDerivative first (partialDerivative second function)) point :=
    ((hpartial second).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hfirst (index : SpatialIndex) : ContDiffAt ℝ 1 (partialDerivative index lapse) point :=
    (hlapse.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hweight := weight_contDiffAt_order 1 base lapse function hpositive
    (hbase.of_le (by norm_num)) (hlapse.of_le (by norm_num)) (hfunction.of_le (by norm_num))
  apply contDiffAt_pi.mpr
  intro first
  apply contDiffAt_pi.mpr
  intro second
  have hhessian : ContDiffAt ℝ 1 (fun other => coordinateHessian base function other first second) point := by
    apply (hsecond first second).sub
    apply ContDiffAt.sum
    intro output _
    exact (contDiffAt_coordinateChristoffel_order 1 hbase hpositive.det_pos.ne' output first second).mul
      ((hpartial output).of_le (by norm_num))
  exact ((((hlapse.of_le (by norm_num)).mul hhessian).add
    ((hfirst first).mul ((hpartial second).of_le (by norm_num)))).add
      ((hfirst second).mul ((hpartial first).of_le (by norm_num)))).neg.div
        hweight (weight_pos base lapse function hpositive).ne'

theorem covectorDivergence_traceReverse_shift
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first))
    (hbase : ContDiffAt ℝ 2 base point) (hlapse : ContDiffAt ℝ 2 lapse point)
    (hfunction : ContDiffAt ℝ 3 function point) :
    covectorDivergence base
      (tensorVectorCovector (traceReverse base (auxiliaryTensor base lapse function))
        (shiftVector base lapse function)) point =
      (∑ output, momentumDensity base (auxiliaryTensor base lapse function) point output *
        shiftVector base lapse function point output) -
      lapseWeight base lapse function point *
        (tensorNormSq base (auxiliaryTensor base lapse function) point -
          tensorTrace base (auxiliaryTensor base lapse function) point ^ 2) := by
  have hbaseOne := hbase.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hlapseOne := hlapse.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hfunctionTwo := hfunction.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)
  have htensor := auxiliaryTensor_contDiffAt_one base lapse function hpositive hbase hlapse hfunction
  have htrace := tensorTrace_contDiffAt_one base (auxiliaryTensor base lapse function)
    hbaseOne htensor hpositive.det_pos.ne'
  have hreverse : ContDiffAt ℝ 1 (traceReverse base (auxiliaryTensor base lapse function)) point :=
    htensor.sub (htrace.smul hbaseOne)
  have hauxSymmetric : (auxiliaryTensor base lapse function point).IsSymm := by
    apply Matrix.IsSymm.ext
    intro first second
    exact auxiliaryTensor_symmetric base lapse function hsymmetric hfunctionTwo second first
  have hreverseSymmetric : (traceReverse base (auxiliaryTensor base lapse function) point).IsSymm :=
    hauxSymmetric.sub (hpositive.isHermitian.isSymm.smul _)
  rw [covectorDivergence_tensor_shift base (traceReverse base (auxiliaryTensor base lapse function))
    lapse function hbaseOne hpositive hsymmetric hreverse hreverseSymmetric hlapseOne hfunctionTwo]
  simp_rw [tensorDivergence_traceReverse base (auxiliaryTensor base lapse function)
    hbaseOne htensor hpositive hsymmetric]
  rw [traceReverse_pairing base (auxiliaryTensor base lapse function) hpositive]

end

end JSPPenrose.WarpedGraph
