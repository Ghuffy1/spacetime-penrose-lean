module

public import JSPPenrose.HessianRicciIdentity
public import JSPPenrose.WarpedGraphConnection

/-!
Contraction of the actual base curvature by the graph inverse metric.
The two rank-one corrections give the two Ricci terms. Their quadratic
correction vanishes by skew symmetry in the curvature directions.
-/

@[expose] public section

set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Matrix
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

private theorem riemann_direction_skew (base : TensorField) (point : SpatialPoint)
    (output first second last : SpatialIndex) :
    coordinateRiemannComponent base point output first second last =
      -coordinateRiemannComponent base point output second first last := by
  unfold coordinateRiemannComponent
  have hsum :
      (∑ index, (coordinateChristoffel base point index second last *
          coordinateChristoffel base point output first index -
        coordinateChristoffel base point index first last *
          coordinateChristoffel base point output second index)) =
      -(∑ index, (coordinateChristoffel base point index first last *
          coordinateChristoffel base point output second index -
        coordinateChristoffel base point index second last *
          coordinateChristoffel base point output first index)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro index _
    ring
  rw [hsum]
  ring

namespace WarpedGraph

theorem baseCurvature_graph_contraction
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ 2 base point) (hpositive : (base point).PosDef)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row)) :
    (∑ first, ∑ second, ∑ third, ∑ fourth,
      (metric base lapse function point)⁻¹ first fourth *
        (metric base lapse function point)⁻¹ second third *
        (∑ output, base point fourth output *
          coordinateRiemannComponent base point output first second third)) =
      coordinateScalarCurvature base point -
        2 * (lapse point ^ 2 / denominator base lapse function point) *
          (∑ first, ∑ second, coordinateGradient base function point first *
            coordinateGradient base function point second * coordinateRicci base point first second) := by
  let inverse := (base point)⁻¹
  let raised := coordinateGradient base function point
  let factor := lapse point ^ 2 / denominator base lapse function point
  let lowered := fun first second third fourth : SpatialIndex =>
    ∑ output, base point fourth output *
      coordinateRiemannComponent base point output first second third
  let ricciValue := ∑ first, ∑ second,
    raised first * raised second * coordinateRicci base point first second
  have hinverse := hpositive.inv.isHermitian.isSymm
  have hinverseBase (first second : SpatialIndex) :
      (∑ index, inverse first index * base point index second) =
        (1 : CovariantTensor) first second := by
    change (inverse * base point) first second = _
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpositive.det_pos.ne')]
  have hbaseInverse (first second : SpatialIndex) :
      (∑ index, base point first index * inverse index second) =
        (1 : CovariantTensor) first second := by
    change (base point * inverse) first second = _
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hpositive.det_pos.ne')]
  have hloweredSkew (first second third fourth : SpatialIndex) :
      lowered first second third fourth = -lowered second first third fourth := by
    dsimp only [lowered]
    simp_rw [riemann_direction_skew base point _ first second]
    simp only [mul_neg, Finset.sum_neg_distrib]
  have hfirst (second third : SpatialIndex) :
      (∑ first, ∑ fourth, inverse first fourth * lowered first second third fourth) =
        coordinateRicci base point third second := by
    dsimp only [lowered]
    simp only [Finset.mul_sum]
    calc
      _ = ∑ first, ∑ output,
          (∑ fourth, inverse first fourth * base point fourth output) *
            coordinateRiemannComponent base point output first second third := by
        apply Finset.sum_congr rfl
        intro first _
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro output _
        apply Finset.sum_congr rfl
        intro fourth _
        ring
      _ = ∑ first, coordinateRiemannComponent base point first first second third := by
        simp only [hinverseBase, Matrix.one_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      _ = _ := (coordinateRicci_eq_riemann_trace base point hsymmetric third second).symm
  have hsecond (first fourth : SpatialIndex) :
      (∑ second, ∑ third, inverse second third * lowered first second third fourth) =
        coordinateRicci base point fourth first := by
    have hraised (output : SpatialIndex) :
        (∑ second, ∑ third, inverse second third *
          coordinateRiemannComponent base point output first second third) =
          ∑ index, inverse output index * coordinateRicci base point index first := by
      simp_rw [riemann_direction_skew base point _ first]
      simp only [mul_neg, Finset.sum_neg_distrib]
      rw [coordinateRiemann_inverse_contraction base hbase hpositive hsymmetric, neg_neg]
    calc
      _ = ∑ output, base point fourth output *
          (∑ second, ∑ third, inverse second third *
            coordinateRiemannComponent base point output first second third) := by
        dsimp only [lowered]
        simp only [Finset.mul_sum]
        calc
          _ = ∑ second, ∑ output, ∑ third, inverse second third *
              (base point fourth output *
                coordinateRiemannComponent base point output first second third) := by
            apply Finset.sum_congr rfl
            intro second _
            exact Finset.sum_comm
          _ = ∑ output, ∑ second, ∑ third, inverse second third *
              (base point fourth output *
                coordinateRiemannComponent base point output first second third) := Finset.sum_comm
          _ = _ := by
            apply Finset.sum_congr rfl
            intro output _
            apply Finset.sum_congr rfl
            intro second _
            apply Finset.sum_congr rfl
            intro third _
            ring
      _ = ∑ index, (∑ output, base point fourth output * inverse output index) *
          coordinateRicci base point index first := by
        simp_rw [hraised]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro index _
        apply Finset.sum_congr rfl
        intro output _
        ring
      _ = _ := by
        simp only [hbaseInverse, Matrix.one_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  let contraction := fun left right : CovariantTensor =>
    ∑ first, ∑ second, ∑ third, ∑ fourth,
      left first fourth * right second third * lowered first second third fourth
  have hcontractRight (left : CovariantTensor) :
      contraction left inverse =
        ∑ first, ∑ fourth, left first fourth * coordinateRicci base point fourth first := by
    dsimp only [contraction]
    calc
      _ = ∑ first, ∑ fourth, left first fourth *
          (∑ second, ∑ third, inverse second third * lowered first second third fourth) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro first _
        calc
          _ = ∑ second, ∑ fourth, ∑ third, left first fourth *
              (inverse second third * lowered first second third fourth) := by
            apply Finset.sum_congr rfl
            intro second _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro fourth _
            apply Finset.sum_congr rfl
            intro third _
            ring
          _ = _ := Finset.sum_comm
      _ = _ := by simp_rw [hsecond]
  have hcontractLeft (right : CovariantTensor) :
      contraction inverse right =
        ∑ second, ∑ third, right second third * coordinateRicci base point third second := by
    dsimp only [contraction]
    calc
      _ = ∑ second, ∑ third, right second third *
          (∑ first, ∑ fourth, inverse first fourth * lowered first second third fourth) := by
        simp only [Finset.mul_sum]
        calc
          _ = ∑ second, ∑ first, ∑ third, ∑ fourth,
              inverse first fourth * right second third * lowered first second third fourth := Finset.sum_comm
          _ = ∑ second, ∑ third, ∑ first, ∑ fourth,
              inverse first fourth * right second third * lowered first second third fourth := by
            apply Finset.sum_congr rfl
            intro second _
            exact Finset.sum_comm
          _ = _ := by
            apply Finset.sum_congr rfl
            intro second _
            apply Finset.sum_congr rfl
            intro third _
            apply Finset.sum_congr rfl
            intro first _
            apply Finset.sum_congr rfl
            intro fourth _
            ring
      _ = _ := by simp_rw [hfirst]
  have hscalar : contraction inverse inverse = coordinateScalarCurvature base point := by
    rw [hcontractRight, Finset.sum_comm]
    unfold coordinateScalarCurvature
    apply Finset.sum_congr rfl
    intro fourth _
    apply Finset.sum_congr rfl
    intro first _
    rw [hinverse.apply first fourth]
  have hleftRank : contraction (Matrix.vecMulVec raised raised) inverse = ricciValue := by
    rw [hcontractRight, Finset.sum_comm]
    dsimp only [ricciValue, Matrix.vecMulVec_apply]
    apply Finset.sum_congr rfl
    intro fourth _
    apply Finset.sum_congr rfl
    intro first _
    ring
  have hrightRank : contraction inverse (Matrix.vecMulVec raised raised) = ricciValue := by
    rw [hcontractLeft, Finset.sum_comm]
    dsimp only [ricciValue, Matrix.vecMulVec_apply]
    apply Finset.sum_congr rfl
    intro third _
    apply Finset.sum_congr rfl
    intro second _
    ring
  have hrankRank : contraction (Matrix.vecMulVec raised raised)
      (Matrix.vecMulVec raised raised) = 0 := by
    have hnegative : contraction (Matrix.vecMulVec raised raised)
        (Matrix.vecMulVec raised raised) =
        -contraction (Matrix.vecMulVec raised raised) (Matrix.vecMulVec raised raised) := by
      dsimp only [contraction, Matrix.vecMulVec_apply]
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro first _
      apply Finset.sum_congr rfl
      intro second _
      apply Finset.sum_congr rfl
      intro third _
      apply Finset.sum_congr rfl
      intro fourth _
      rw [hloweredSkew second first]
      ring
    linarith only [hnegative]
  have hexpand :
      contraction (inverse - factor • Matrix.vecMulVec raised raised)
        (inverse - factor • Matrix.vecMulVec raised raised) =
      contraction inverse inverse - factor * contraction inverse (Matrix.vecMulVec raised raised) -
        factor * contraction (Matrix.vecMulVec raised raised) inverse +
        factor ^ 2 * contraction (Matrix.vecMulVec raised raised) (Matrix.vecMulVec raised raised) := by
    dsimp only [contraction]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro second _
    apply Finset.sum_congr rfl
    intro third _
    apply Finset.sum_congr rfl
    intro fourth _
    ring
  change contraction (metric base lapse function point)⁻¹
    (metric base lapse function point)⁻¹ = coordinateScalarCurvature base point - 2 * factor * ricciValue
  rw [metric_inverse base lapse function hpositive]
  change contraction (inverse - factor • Matrix.vecMulVec raised raised)
    (inverse - factor • Matrix.vecMulVec raised raised) = _
  rw [hexpand, hscalar, hrightRank, hleftRank, hrankRank]
  ring

end WarpedGraph

end

end JSPPenrose
