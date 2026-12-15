module

public import JSPPenrose.WarpedGraphGaussEquation
public import JSPPenrose.CoordinateRicciTrace

/-!
The scalar contraction uses the actual graph inverse. The mixed curvature
of the explicit pulled connection contracts to the lapse Hessian term.
-/

@[expose] public section

set_option maxHeartbeats 2400000

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Matrix
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

theorem coordinateScalarCurvature_eq_lowered_riemann
    (metric : TensorField) {point : SpatialPoint} (hpositive : (metric point).PosDef)
    (hsymmetric : ∀ row column, (fun other => metric other row column) =
      (fun other => metric other column row)) :
    coordinateScalarCurvature metric point =
      ∑ first, ∑ second, ∑ third, ∑ fourth,
        (metric point)⁻¹ first fourth * (metric point)⁻¹ second third *
          (∑ output, metric point fourth output *
            coordinateRiemannComponent metric point output first second third) := by
  have hinverse := Matrix.nonsing_inv_mul (metric point)
    ((Matrix.isUnit_iff_isUnit_det _).mp hpositive.isUnit)
  have hinverseSymmetric := hpositive.inv.isHermitian.isSymm
  have hcontract (first output : SpatialIndex) :
      (∑ fourth, (metric point)⁻¹ first fourth * metric point fourth output) =
        if first = output then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun matrix : CovariantTensor => matrix first output) hinverse
  have hinner (first second third : SpatialIndex) :
      (∑ fourth, (metric point)⁻¹ first fourth * (metric point)⁻¹ second third *
        (∑ output, metric point fourth output *
          coordinateRiemannComponent metric point output first second third)) =
      (metric point)⁻¹ second third * coordinateRiemannComponent metric point first first second third := by
    calc
      _ = (metric point)⁻¹ second third *
          ∑ output, (∑ fourth, (metric point)⁻¹ first fourth * metric point fourth output) *
            coordinateRiemannComponent metric point output first second third := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro output _
        apply Finset.sum_congr rfl
        intro fourth _
        ring
      _ = _ := by simp [hcontract, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
  simp_rw [hinner]
  unfold coordinateScalarCurvature
  simp_rw [coordinateRicci_eq_riemann_trace metric point hsymmetric]
  calc
    _ = ∑ second, ∑ third, ∑ first,
        (metric point)⁻¹ second third * coordinateRiemannComponent metric point first first third second := by
      simp only [Finset.mul_sum]
    _ = ∑ third, ∑ first, ∑ second,
        (metric point)⁻¹ second third * coordinateRiemannComponent metric point first first third second := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro third _
      rw [Finset.sum_comm]
    _ = ∑ first, ∑ third, ∑ second,
        (metric point)⁻¹ second third * coordinateRiemannComponent metric point first first third second :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro first _
      apply Finset.sum_congr rfl
      intro third _
      apply Finset.sum_congr rfl
      intro second _
      rw [hinverseSymmetric.apply third second]

namespace WarpedGraph

private theorem sum_option (expression : Option SpatialIndex → ℝ) :
    (∑ index, expression index) = expression none + ∑ index, expression (some index) := by
  exact Fintype.sum_option expression

private theorem pair_single (f : SpatialIndex → ℝ) (k : SpatialIndex) :
    (∑ x, f x * (Pi.single k (1:ℝ) : SpatialIndex → ℝ) x) = f k :=
  dotProduct_single_one f k

theorem pulledCurvature_graph_pair
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ 1 base point) (hpositive : (base point).PosDef)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row))
    (hlapse : ContDiffAt ℝ 2 lapse point) (hfunction : ContDiffAt ℝ 2 function point)
    (first second third fourth : SpatialIndex) :
    liftedPair base point
        (pulledCurvature base lapse function point first second *ᵥ graphTangent lapse function point third)
        (graphTangent lapse function point fourth) =
      (∑ output, base point fourth output * coordinateRiemannComponent base point output first second third) +
        lapse point * partialDerivative third function point *
          (partialDerivative first function point * coordinateHessian base lapse point second fourth -
            partialDerivative second function point * coordinateHessian base lapse point first fourth) +
        lapse point * partialDerivative fourth function point *
          (partialDerivative second function point * coordinateHessian base lapse point first third -
            partialDerivative first function point * coordinateHessian base lapse point second third) := by
  let curvature := pulledCurvature base lapse function point first second
  have hhorizontal (row : SpatialIndex) :
      (curvature *ᵥ graphTangent lapse function point third) (some row) =
        coordinateRiemannComponent base point row first second third +
          lapse point * partialDerivative third function point * curvature (some row) none := by
    change (∑ input, curvature (some row) input * graphTangent lapse function point third input) = _
    rw [sum_option]
    simp only [graphTangent]
    rw [pair_single (fun x => curvature (some row) (some x)) third,
      show curvature (some row) (some third) =
        coordinateRiemannComponent base point row first second third from
          pulledCurvature_horizontal base lapse function point first second row third]
    ring
  have hvertical : (curvature *ᵥ graphTangent lapse function point third) none =
      curvature none (some third) := by
    change (∑ input, curvature none input * graphTangent lapse function point third input) = _
    rw [sum_option]
    simp only [graphTangent]
    rw [show curvature none none = 0 from pulledCurvature_vertical base lapse function point first second,
      zero_mul, zero_add, pair_single (fun x => curvature none (some x)) third]
  have hraise (direction : SpatialIndex) :
      base point *ᵥ ((base point)⁻¹ *ᵥ
        (fun index => coordinateHessian base lapse point direction index)) =
        fun index => coordinateHessian base lapse point direction index := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpositive.isUnit), Matrix.one_mulVec]
  have hpair : liftedPair base point
      (curvature *ᵥ graphTangent lapse function point third) (graphTangent lapse function point fourth) =
      (∑ output, base point fourth output *
        (curvature *ᵥ graphTangent lapse function point third) (some output)) +
        (curvature *ᵥ graphTangent lapse function point third) none *
          (lapse point * partialDerivative fourth function point) := by
    change ((fun output => (curvature *ᵥ graphTangent lapse function point third) (some output)) ⬝ᵥ
        (base point *ᵥ Pi.single fourth (1 : ℝ))) +
      (curvature *ᵥ graphTangent lapse function point third) none *
        (lapse point * partialDerivative fourth function point) = _
    rw [Matrix.mulVec_single_one]
    simp only [dotProduct]
    apply congrArg (fun value : ℝ => value +
      (curvature *ᵥ graphTangent lapse function point third) none *
        (lapse point * partialDerivative fourth function point))
    apply Finset.sum_congr rfl
    intro output _
    change _ * base point output fourth = _
    rw [congrFun (hsymmetric output fourth) point]
    ring
  rw [hpair]
  simp_rw [hhorizontal]
  rw [hvertical]
  dsimp only [curvature]
  rw [pulledCurvature_vertical_horizontal base lapse function hlapse hfunction]
  simp_rw [pulledCurvature_horizontal_vertical base lapse function hbase hpositive hsymmetric hlapse hfunction]
  have hcancel (direction : SpatialIndex) :
      (∑ output, base point fourth output *
        (∑ index, (base point)⁻¹ output index * coordinateHessian base lapse point direction index)) =
      coordinateHessian base lapse point direction fourth := by
    exact congrFun (hraise direction) fourth
  have hsum : (∑ output, base point fourth output *
      (coordinateRiemannComponent base point output first second third +
        lapse point * partialDerivative third function point *
          (partialDerivative first function point *
              (∑ index, (base point)⁻¹ output index * coordinateHessian base lapse point second index) -
            partialDerivative second function point *
              (∑ index, (base point)⁻¹ output index * coordinateHessian base lapse point first index)))) =
      (∑ output, base point fourth output * coordinateRiemannComponent base point output first second third) +
        lapse point * partialDerivative third function point *
          (partialDerivative first function point * coordinateHessian base lapse point second fourth -
            partialDerivative second function point * coordinateHessian base lapse point first fourth) := by
    calc
      _ = (∑ output, base point fourth output * coordinateRiemannComponent base point output first second third) +
          lapse point * partialDerivative third function point *
            (partialDerivative first function point *
                (∑ output, base point fourth output *
                  (∑ index, (base point)⁻¹ output index * coordinateHessian base lapse point second index)) -
              partialDerivative second function point *
                (∑ output, base point fourth output *
                  (∑ index, (base point)⁻¹ output index * coordinateHessian base lapse point first index))) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro output _
        simp only [mul_add,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]
        congr 1
        congr 1
        all_goals
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = _ := by rw [hcancel, hcancel]
  rw [hsum]
  ring

private theorem mixed_lapse_contraction (inverse hessian : CovariantTensor)
    (covector : SpatialIndex → ℝ) (hinverse : inverse.IsSymm) :
    (∑ first, ∑ second, ∑ third, ∑ fourth,
      inverse first fourth * inverse second third *
        (covector third * (covector first * hessian second fourth - covector second * hessian first fourth) +
          covector fourth * (covector second * hessian first third - covector first * hessian second third))) =
      2 * ((inverse *ᵥ covector) ⬝ᵥ (hessian *ᵥ (inverse *ᵥ covector)) -
        (covector ⬝ᵥ (inverse *ᵥ covector)) *
          (∑ first, ∑ second, inverse first second * hessian first second)) := by
  let component := fun first second third fourth =>
    inverse first fourth * inverse second third
  have hfirst : (∑ first, ∑ second, ∑ third, ∑ fourth,
      component first second third fourth * covector third * covector first * hessian second fourth) =
      (inverse *ᵥ covector) ⬝ᵥ (hessian *ᵥ (inverse *ᵥ covector)) := by
    change _ = ∑ second, (∑ third, inverse second third * covector third) *
      (∑ fourth, hessian second fourth * (∑ first, inverse fourth first * covector first))
    calc
      _ = ∑ second, ∑ third, ∑ first, ∑ fourth,
          component first second third fourth * covector third * covector first * hessian second fourth := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro second _
        rw [Finset.sum_comm]
      _ = ∑ second, ∑ third, ∑ fourth, ∑ first,
          component first second third fourth * covector third * covector first * hessian second fourth := by
        apply Finset.sum_congr rfl
        intro second _
        apply Finset.sum_congr rfl
        intro third _
        exact Finset.sum_comm
      _ = _ := by
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro second _
        apply Finset.sum_congr rfl
        intro third _
        apply Finset.sum_congr rfl
        intro fourth _
        apply Finset.sum_congr rfl
        intro first _
        dsimp only [component]
        rw [hinverse.apply first fourth]
        ring
  have hsecond : (∑ first, ∑ second, ∑ third, ∑ fourth,
      component first second third fourth * covector third * covector second * hessian first fourth) =
      (covector ⬝ᵥ (inverse *ᵥ covector)) *
        (∑ first, ∑ second, inverse first second * hessian first second) := by
    change _ = (∑ second, covector second * (∑ third, inverse second third * covector third)) *
      (∑ first, ∑ fourth, inverse first fourth * hessian first fourth)
    calc
      _ = ∑ second, ∑ third, ∑ first, ∑ fourth,
          component first second third fourth * covector third * covector second * hessian first fourth := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro second _
        rw [Finset.sum_comm]
      _ = _ := by
        conv_rhs => lhs; simp only [Finset.mul_sum]
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro second _
        apply Finset.sum_congr rfl
        intro third _
        apply Finset.sum_congr rfl
        intro first _
        apply Finset.sum_congr rfl
        intro fourth _
        dsimp only [component]
        ring
  have hthird : (∑ first, ∑ second, ∑ third, ∑ fourth,
      component first second third fourth * covector fourth * covector second * hessian first third) =
      (inverse *ᵥ covector) ⬝ᵥ (hessian *ᵥ (inverse *ᵥ covector)) := by
    change _ = ∑ first, (∑ fourth, inverse first fourth * covector fourth) *
      (∑ third, hessian first third * (∑ second, inverse third second * covector second))
    calc
      _ = ∑ first, ∑ third, ∑ fourth, ∑ second,
          component first second third fourth * covector fourth * covector second * hessian first third := by
        apply Finset.sum_congr rfl
        intro first _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro third _
        exact Finset.sum_comm
      _ = ∑ first, ∑ fourth, ∑ third, ∑ second,
          component first second third fourth * covector fourth * covector second * hessian first third := by
        apply Finset.sum_congr rfl
        intro first _
        exact Finset.sum_comm
      _ = _ := by
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro first _
        apply Finset.sum_congr rfl
        intro fourth _
        apply Finset.sum_congr rfl
        intro third _
        apply Finset.sum_congr rfl
        intro second _
        dsimp only [component]
        rw [hinverse.apply second third]
        ring
  have hfourth : (∑ first, ∑ second, ∑ third, ∑ fourth,
      component first second third fourth * covector fourth * covector first * hessian second third) =
      (covector ⬝ᵥ (inverse *ᵥ covector)) *
        (∑ first, ∑ second, inverse first second * hessian first second) := by
    change _ = (∑ first, covector first * (∑ fourth, inverse first fourth * covector fourth)) *
      (∑ second, ∑ third, inverse second third * hessian second third)
    calc
      _ = ∑ first, ∑ second, ∑ fourth, ∑ third,
          component first second third fourth * covector fourth * covector first * hessian second third := by
        apply Finset.sum_congr rfl
        intro first _
        apply Finset.sum_congr rfl
        intro second _
        exact Finset.sum_comm
      _ = ∑ first, ∑ fourth, ∑ second, ∑ third,
          component first second third fourth * covector fourth * covector first * hessian second third := by
        apply Finset.sum_congr rfl
        intro first _
        exact Finset.sum_comm
      _ = _ := by
        conv_rhs => lhs; simp only [Finset.mul_sum]
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro first _
        apply Finset.sum_congr rfl
        intro fourth _
        apply Finset.sum_congr rfl
        intro second _
        apply Finset.sum_congr rfl
        intro third _
        dsimp only [component]
        ring
  calc
    _ = (∑ first, ∑ second, ∑ third, ∑ fourth,
        component first second third fourth * covector third * covector first * hessian second fourth) -
      (∑ first, ∑ second, ∑ third, ∑ fourth,
        component first second third fourth * covector third * covector second * hessian first fourth) +
      (∑ first, ∑ second, ∑ third, ∑ fourth,
        component first second third fourth * covector fourth * covector second * hessian first third) -
      (∑ first, ∑ second, ∑ third, ∑ fourth,
        component first second third fourth * covector fourth * covector first * hessian second third) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro first _
      apply Finset.sum_congr rfl
      intro second _
      apply Finset.sum_congr rfl
      intro third _
      apply Finset.sum_congr rfl
      intro fourth _
      dsimp only [component]
      ring
    _ = _ := by rw [hfirst, hsecond, hthird, hfourth]; ring


theorem lapseHessian_graph_contraction
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) :
    (∑ first, ∑ second, ∑ third, ∑ fourth,
      (metric base lapse function point)⁻¹ first fourth *
        (metric base lapse function point)⁻¹ second third *
        (lapse point * partialDerivative third function point *
            (partialDerivative first function point * coordinateHessian base lapse point second fourth -
              partialDerivative second function point * coordinateHessian base lapse point first fourth) +
          lapse point * partialDerivative fourth function point *
            (partialDerivative second function point * coordinateHessian base lapse point first third -
              partialDerivative first function point * coordinateHessian base lapse point second third))) =
      (2 * lapse point / denominator base lapse function point) *
        (coordinateGradient base function point ⬝ᵥ
            (coordinateHessian base lapse point *ᵥ coordinateGradient base function point) -
          gradientPairing base function function point *
            tensorTrace base (coordinateHessian base lapse) point) := by
  let inverse := (metric base lapse function point)⁻¹
  let hessian := coordinateHessian base lapse point
  let covector := fun index => partialDerivative index function point
  let raised := coordinateGradient base function point
  let denominator := denominator base lapse function point
  let pairing := gradientPairing base function function point
  let quadratic := raised ⬝ᵥ (hessian *ᵥ raised)
  let trace := tensorTrace base (coordinateHessian base lapse) point
  have hinverse := (metric_posDef base lapse function hpositive).inv.isHermitian.isSymm
  have hdenominator : denominator ≠ 0 := (denominator_pos base lapse function hpositive).ne'
  have hraised : inverse *ᵥ covector = denominator⁻¹ • raised := by
    simpa only [one_div] using metric_inverse_covector base lapse function hpositive
  have hnorm : covector ⬝ᵥ (inverse *ᵥ covector) = denominator⁻¹ * pairing := by
    rw [hraised, dotProduct_smul, smul_eq_mul]
    rfl
  have hquadratic : (inverse *ᵥ covector) ⬝ᵥ (hessian *ᵥ (inverse *ᵥ covector)) =
      denominator⁻¹ ^ 2 * quadratic := by
    rw [hraised, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  have htrace : (∑ first, ∑ second, inverse first second * hessian first second) =
      trace - (lapse point ^ 2 / denominator) * quadratic := by
    simp only [inverse, metric_inverse base lapse function hpositive, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
    change trace - (∑ first, ∑ second,
      (lapse point ^ 2 / denominator) * (raised first * raised second) * hessian first second) = _
    congr 1
    dsimp only [quadratic]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro second _
    ring
  have hraw := mixed_lapse_contraction inverse hessian covector hinverse
  change _ = 2 * ((inverse *ᵥ covector) ⬝ᵥ (hessian *ᵥ (inverse *ᵥ covector)) -
    (covector ⬝ᵥ (inverse *ᵥ covector)) * (∑ first, ∑ second, inverse first second * hessian first second)) at hraw
  rw [hquadratic, hnorm, htrace] at hraw
  have hsum : (∑ first, ∑ second, ∑ third, ∑ fourth,
      inverse first fourth * inverse second third *
        (lapse point * covector third *
            (covector first * hessian second fourth - covector second * hessian first fourth) +
          lapse point * covector fourth *
            (covector second * hessian first third - covector first * hessian second third))) =
      lapse point * (∑ first, ∑ second, ∑ third, ∑ fourth,
        inverse first fourth * inverse second third *
          (covector third * (covector first * hessian second fourth - covector second * hessian first fourth) +
            covector fourth * (covector second * hessian first third - covector first * hessian second third))) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro second _
    apply Finset.sum_congr rfl
    intro third _
    apply Finset.sum_congr rfl
    intro fourth _
    ring
  change _ = (2 * lapse point / denominator) * (quadratic - pairing * trace)
  rw [hsum, hraw]
  have hdenominatorFormula : denominator = 1 + lapse point ^ 2 * pairing := rfl
  have hinverseIdentity : denominator⁻¹ ^ 2 * (1 + lapse point ^ 2 * pairing) = denominator⁻¹ := by
    rw [← hdenominatorFormula, pow_two, mul_assoc, inv_mul_cancel₀ hdenominator, mul_one]
  calc
    _ = 2 * lapse point *
        ((denominator⁻¹ ^ 2 * (1 + lapse point ^ 2 * pairing)) * quadratic -
          denominator⁻¹ * pairing * trace) := by ring
    _ = _ := by rw [hinverseIdentity]; ring

end WarpedGraph
end

end JSPPenrose
