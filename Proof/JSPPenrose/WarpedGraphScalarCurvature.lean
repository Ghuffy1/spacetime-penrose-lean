module

public import JSPPenrose.WarpedGraphCurvatureContraction
public import JSPPenrose.WarpedGraphBaseCurvature

/-!
The scalar curvature of the actual variable-lapse graph metric is obtained
by contracting its proved Gauss equation with its actual inverse metric.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.WarpedGraph

noncomputable section

open Matrix
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

private theorem shape_contraction (inverse tensor : CovariantTensor)
    (hinverse : inverse.IsSymm) (htensor : tensor.IsSymm) :
    (∑ first, ∑ second, ∑ third, ∑ fourth,
      inverse first fourth * inverse second third *
        (tensor second third * tensor first fourth - tensor first third * tensor second fourth)) =
      (∑ first, ∑ second, inverse first second * tensor first second) ^ 2 -
        ∑ first, ∑ second, ∑ third, ∑ fourth,
          inverse first third * inverse second fourth * tensor first second * tensor third fourth := by
  have htrace : (∑ first, ∑ second, ∑ third, ∑ fourth,
      inverse first fourth * inverse second third * tensor second third * tensor first fourth) =
      (∑ first, ∑ second, inverse first second * tensor first second) ^ 2 := by
    rw [pow_two]
    calc
      _ = ∑ first, ∑ second, ∑ fourth, ∑ third,
          inverse first fourth * inverse second third * tensor second third * tensor first fourth := by
        apply Finset.sum_congr rfl
        intro first _
        apply Finset.sum_congr rfl
        intro second _
        exact Finset.sum_comm
      _ = ∑ first, ∑ fourth, ∑ second, ∑ third,
          inverse first fourth * inverse second third * tensor second third * tensor first fourth := by
        apply Finset.sum_congr rfl
        intro first _
        exact Finset.sum_comm
      _ = _ := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro first _
        apply Finset.sum_congr rfl
        intro fourth _
        apply Finset.sum_congr rfl
        intro second _
        apply Finset.sum_congr rfl
        intro third _
        ring
  have hnorm : (∑ first, ∑ second, ∑ third, ∑ fourth,
      inverse first fourth * inverse second third * tensor first third * tensor second fourth) =
      ∑ first, ∑ second, ∑ third, ∑ fourth,
        inverse first third * inverse second fourth * tensor first second * tensor third fourth := by
    calc
      _ = ∑ first, ∑ third, ∑ second, ∑ fourth,
          inverse first fourth * inverse second third * tensor first third * tensor second fourth := by
        apply Finset.sum_congr rfl
        intro first _
        rw [Finset.sum_comm]
      _ = ∑ first, ∑ third, ∑ fourth, ∑ second,
          inverse first fourth * inverse second third * tensor first third * tensor second fourth := by
        apply Finset.sum_congr rfl
        intro first _
        apply Finset.sum_congr rfl
        intro third _
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro first _
        apply Finset.sum_congr rfl
        intro third _
        apply Finset.sum_congr rfl
        intro fourth _
        apply Finset.sum_congr rfl
        intro second _
        rw [hinverse.apply third second, htensor.apply fourth second]
  calc
    _ = (∑ first, ∑ second, ∑ third, ∑ fourth,
        inverse first fourth * inverse second third * tensor second third * tensor first fourth) -
      (∑ first, ∑ second, ∑ third, ∑ fourth,
        inverse first fourth * inverse second third * tensor first third * tensor second fourth) := by
      simp only [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro first _
      apply Finset.sum_congr rfl
      intro second _
      apply Finset.sum_congr rfl
      intro third _
      apply Finset.sum_congr rfl
      intro fourth _
      ring
    _ = _ := by rw [htrace, hnorm]

private theorem graph_shape_contraction
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row))
    (hfunction : ContDiffAt ℝ 2 function point) :
    (∑ first, ∑ second, ∑ third, ∑ fourth,
      (metric base lapse function point)⁻¹ first fourth *
        (metric base lapse function point)⁻¹ second third *
        (gaussForm base lapse function point second third * gaussForm base lapse function point first fourth -
          gaussForm base lapse function point first third * gaussForm base lapse function point second fourth)) =
      (tensorTrace (metric base lapse function) (gaussForm base lapse function) point) ^ 2 -
        tensorNormSq (metric base lapse function) (gaussForm base lapse function) point := by
  have hshape : (gaussForm base lapse function point).IsSymm := by
    apply Matrix.IsSymm.ext
    intro row column
    have h := auxiliaryTensor_symmetric base lapse function hsymmetric hfunction row column
    rw [auxiliaryTensor_eq_normalized_unnormalizedTensor base lapse function] at h
    change -(weight base lapse function point)⁻¹ * unnormalizedTensor base lapse function point row column =
      -(weight base lapse function point)⁻¹ * unnormalizedTensor base lapse function point column row at h
    have hN := mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero (weight_pos base lapse function hpositive).ne')) h
    simp only [gaussForm, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    rw [hN]
    ring
  exact shape_contraction (metric base lapse function point)⁻¹
    (gaussForm base lapse function point) (metric_posDef base lapse function hpositive).inv.isHermitian.isSymm hshape

private theorem metric_symmetric_field
    (base : TensorField) (lapse function : SpatialPoint → ℝ)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row)) (row column : SpatialIndex) :
    (fun other => metric base lapse function other row column) =
      (fun other => metric base lapse function other column row) := by
  funext other
  simp only [metric, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  rw [congrFun (hsymmetric row column) other]
  ring

private theorem scalarCurvature_eq_base_contraction
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {region : Set SpatialPoint}
    (hregion : IsOpen region) {point : SpatialPoint} (hpoint : point ∈ region)
    (hpositive : ∀ other ∈ region, (base other).PosDef)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row))
    (hbase : ∀ other ∈ region, ContDiffAt ℝ 2 base other)
    (hlapse : ∀ other ∈ region, ContDiffAt ℝ 2 lapse other)
    (hfunction : ∀ other ∈ region, ContDiffAt ℝ 3 function other) :
    coordinateScalarCurvature (metric base lapse function) point =
      (∑ first, ∑ second, ∑ third, ∑ fourth,
        (metric base lapse function point)⁻¹ first fourth *
          (metric base lapse function point)⁻¹ second third *
          (∑ output, base point fourth output * coordinateRiemannComponent base point output first second third)) +
      (2 * lapse point / denominator base lapse function point) *
        (coordinateGradient base function point ⬝ᵥ
            (coordinateHessian base lapse point *ᵥ coordinateGradient base function point) -
          gradientPairing base function function point * tensorTrace base (coordinateHessian base lapse) point) +
      ((tensorTrace (metric base lapse function) (gaussForm base lapse function) point) ^ 2 -
        tensorNormSq (metric base lapse function) (gaussForm base lapse function) point) := by
  have hp := hpositive point hpoint
  rw [coordinateScalarCurvature_eq_lowered_riemann (metric base lapse function)
    (metric_posDef base lapse function hp) (metric_symmetric_field base lapse function hsymmetric)]
  have hlowered (first second third fourth : SpatialIndex) :
      (∑ output, metric base lapse function point fourth output *
          coordinateRiemannComponent (metric base lapse function) point output first second third) =
        liftedPair base point
            (pulledCurvature base lapse function point first second *ᵥ graphTangent lapse function point third)
            (graphTangent lapse function point fourth) +
          gaussForm base lapse function point second third * gaussForm base lapse function point first fourth -
          gaussForm base lapse function point first third * gaussForm base lapse function point second fourth := by
    calc
      _ = ∑ output, metric base lapse function point output fourth *
          coordinateRiemannComponent (metric base lapse function) point output first second third := by
        apply Finset.sum_congr rfl
        intro output _
        rw [congrFun (metric_symmetric_field base lapse function hsymmetric fourth output) point]
      _ = _ := gauss_equation base lapse function hregion hpoint hpositive hsymmetric hbase hlapse hfunction
        first second third fourth
  simp_rw [hlowered]
  simp_rw [pulledCurvature_graph_pair base lapse function ((hbase point hpoint).of_le (by norm_num)) hp
    hsymmetric (hlapse point hpoint) ((hfunction point hpoint).of_le (by norm_num))]
  let inverse := (metric base lapse function point)⁻¹
  let mixed := fun first second third fourth =>
    lapse point * partialDerivative third function point *
        (partialDerivative first function point * coordinateHessian base lapse point second fourth -
          partialDerivative second function point * coordinateHessian base lapse point first fourth) +
      lapse point * partialDerivative fourth function point *
        (partialDerivative second function point * coordinateHessian base lapse point first third -
          partialDerivative first function point * coordinateHessian base lapse point second third)
  have hexpansion : (∑ first, ∑ second, ∑ third, ∑ fourth,
      inverse first fourth * inverse second third *
        (((∑ output, base point fourth output * coordinateRiemannComponent base point output first second third) +
          mixed first second third fourth) +
          gaussForm base lapse function point second third * gaussForm base lapse function point first fourth -
          gaussForm base lapse function point first third * gaussForm base lapse function point second fourth)) =
      (∑ first, ∑ second, ∑ third, ∑ fourth,
        inverse first fourth * inverse second third *
          (∑ output, base point fourth output * coordinateRiemannComponent base point output first second third)) +
      (∑ first, ∑ second, ∑ third, ∑ fourth,
        inverse first fourth * inverse second third * mixed first second third fourth) +
      (∑ first, ∑ second, ∑ third, ∑ fourth,
        inverse first fourth * inverse second third *
          (gaussForm base lapse function point second third * gaussForm base lapse function point first fourth -
            gaussForm base lapse function point first third * gaussForm base lapse function point second fourth)) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro second _
    apply Finset.sum_congr rfl
    intro third _
    apply Finset.sum_congr rfl
    intro fourth _
    ring
  have hregroup (first second third fourth : SpatialIndex) :
      (∑ output, base point fourth output * coordinateRiemannComponent base point output first second third) +
          lapse point * partialDerivative third function point *
            (partialDerivative first function point * coordinateHessian base lapse point second fourth -
              partialDerivative second function point * coordinateHessian base lapse point first fourth) +
          lapse point * partialDerivative fourth function point *
            (partialDerivative second function point * coordinateHessian base lapse point first third -
              partialDerivative first function point * coordinateHessian base lapse point second third) =
        (∑ output, base point fourth output * coordinateRiemannComponent base point output first second third) +
          mixed first second third fourth := by
    dsimp only [mixed]
    ring
  simp_rw [hregroup]
  change (∑ first, ∑ second, ∑ third, ∑ fourth,
    inverse first fourth * inverse second third *
      (((∑ output, base point fourth output * coordinateRiemannComponent base point output first second third) +
        mixed first second third fourth) +
        gaussForm base lapse function point second third * gaussForm base lapse function point first fourth -
        gaussForm base lapse function point first third * gaussForm base lapse function point second fourth)) = _
  rw [hexpansion]
  rw [show (∑ first, ∑ second, ∑ third, ∑ fourth,
      inverse first fourth * inverse second third * mixed first second third fourth) = _
    from lapseHessian_graph_contraction base lapse function hp]
  rw [show (∑ first, ∑ second, ∑ third, ∑ fourth,
      inverse first fourth * inverse second third *
        (gaussForm base lapse function point second third * gaussForm base lapse function point first fourth -
          gaussForm base lapse function point first third * gaussForm base lapse function point second fourth)) = _
    from graph_shape_contraction base lapse function hp hsymmetric ((hfunction point hpoint).of_le (by norm_num))]

theorem scalarCurvature_gauss
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {region : Set SpatialPoint}
    (hregion : IsOpen region) {point : SpatialPoint} (hpoint : point ∈ region)
    (hpositive : ∀ other ∈ region, (base other).PosDef)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row))
    (hbase : ∀ other ∈ region, ContDiffAt ℝ 2 base other)
    (hlapse : ∀ other ∈ region, ContDiffAt ℝ 2 lapse other)
    (hfunction : ∀ other ∈ region, ContDiffAt ℝ 3 function other) :
    coordinateScalarCurvature (metric base lapse function) point =
      coordinateScalarCurvature base point -
        2 * (lapse point ^ 2 / denominator base lapse function point) *
          (∑ first, ∑ second, coordinateGradient base function point first *
            coordinateGradient base function point second * coordinateRicci base point first second) +
      (2 * lapse point / denominator base lapse function point) *
        (coordinateGradient base function point ⬝ᵥ
            (coordinateHessian base lapse point *ᵥ coordinateGradient base function point) -
          gradientPairing base function function point * tensorTrace base (coordinateHessian base lapse) point) +
      ((tensorTrace (metric base lapse function) (gaussForm base lapse function) point) ^ 2 -
        tensorNormSq (metric base lapse function) (gaussForm base lapse function) point) := by
  rw [scalarCurvature_eq_base_contraction base lapse function hregion hpoint hpositive hsymmetric
    hbase hlapse hfunction, baseCurvature_graph_contraction base lapse function
      (hbase point hpoint) (hpositive point hpoint) hsymmetric]

end

end JSPPenrose.WarpedGraph
