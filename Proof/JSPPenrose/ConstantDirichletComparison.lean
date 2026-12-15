module

public import JSPPenrose.ScalarInteriorH2
public import EllipticPdes.Existence.Garding
public import EllipticPdes.Regularity.Local.WeakSolution

/-!
A constant-coefficient Dirichlet comparison on a bounded ball, with
explicit value and gradient bounds in the L2 datum. The Poincaré
constant is determined by the containing box before the matrix.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity

def constantOperator (matrix : CovariantTensor) (ellipticity matrixBound : ℝ)
    (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound)
    (hbound : ∀ row column, |matrix row column| ≤ matrixBound)
    (hcoercive : ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ ⟪Elliptic.matrixCLM matrix vector, vector⟫) :
    FullEllipticOp 3 where
  a := fun _ => matrix
  lam := ellipticity
  Λ := matrixBound
  lam_pos := hellipticity
  Λ_nonneg := hmatrixBound
  measurable _ _ := measurable_const
  bdd row column := Eventually.of_forall fun _ => hbound row column
  elliptic := Eventually.of_forall fun _ vector => by
    have h := hcoercive (WithLp.toLp 2 vector)
    have hnorm : ‖(WithLp.toLp 2 vector : SpatialPoint)‖ ^ 2 = ∑ index, vector index ^ 2 := by
      simp [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    rw [hnorm] at h
    refine h.trans_eq ?_
    rw [real_inner_comm, Elliptic.matrixCLM, Matrix.inner_toEuclideanCLM]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro column _
    ring
  b := fun _ _ => 0
  c := fun _ => 0
  Bsup := 0
  Csup := 0
  Bsup_nonneg := le_rfl
  Csup_nonneg := le_rfl
  b_meas _ := measurable_const
  c_meas := measurable_const
  b_bdd _ := Eventually.of_forall fun _ => by simp
  c_bdd := Eventually.of_forall fun _ => by simp

theorem ball_poincare (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (function : H01 (ball center radius)) :
    ‖(function : H1amb (ball center radius)) 0‖ ^ 2 ≤
      (2 * radius ^ 2 / 3) *
        ∑ index : SpatialIndex, ‖(function : H1amb (ball center radius)) index.succ‖ ^ 2 := by
  let lower : SpatialIndex → ℝ := fun index => center index - radius
  let upper : SpatialIndex → ℝ := fun index => center index + radius
  have hbox : ball center radius ⊆ EllipticPdes.Poincare.euclBox lower upper := by
    intro point hpoint
    have hnorm : ‖point - center‖ < radius := by simpa only [mem_ball, dist_eq_norm] using hpoint
    change ∀ index, point index ∈ Ioo (lower index) (upper index)
    intro index
    have hcoordinate : |point index - center index| < radius := by
      apply lt_of_le_of_lt _ hnorm
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (point - center) index
    exact ⟨by dsimp [lower]; linarith [(abs_lt.mp hcoordinate).1],
      by dsimp [upper]; linarith [(abs_lt.mp hcoordinate).2]⟩
  have h := EllipticPdes.Poincare.poincare_H01_of_subset_euclBox
    (fun _ => by dsimp [lower, upper]; linarith) hbox
    (L := 2 * radius) (fun _ => by dsimp [lower, upper]; ring_nf; exact le_rfl) function.property
  have hconstant : (2 * radius) ^ 2 / (2 * ((2 : ℝ) + 1)) =
      2 * radius ^ 2 / 3 := by ring
  simpa only [Nat.cast_ofNat, hconstant] using h

theorem constant_dirichlet_value_gradient_bounds
    (matrix : CovariantTensor) (ellipticity matrixBound : ℝ)
    (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound)
    (hbound : ∀ row column, |matrix row column| ≤ matrixBound)
    (hcoercive : ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ ⟪Elliptic.matrixCLM matrix vector, vector⟫)
    (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (source : L2D (ball center radius))
    (function : H01 (ball center radius))
    (hsolution : ∀ test : H01 (ball center radius),
      (constantOperator matrix ellipticity matrixBound hellipticity hmatrixBound hbound hcoercive).fullBilin
        (ball center radius) function test =
          ∫ point in ball center radius, (source point : ℝ) * ((test : H1amb (ball center radius)) 0 point : ℝ)) :
    ‖(function : H1amb (ball center radius)) 0‖ ≤
      ((2 * radius ^ 2 / 3) / ellipticity) * ‖source‖ ∧
    (∑ index : SpatialIndex, ‖(function : H1amb (ball center radius)) index.succ‖ ^ 2) ≤
      ((2 * radius ^ 2 / 3) / ellipticity ^ 2) * ‖source‖ ^ 2 := by
  let operator := constantOperator matrix ellipticity matrixBound hellipticity hmatrixBound hbound hcoercive
  let valueNorm := ‖(function : H1amb (ball center radius)) 0‖
  let gradientSquare := ∑ index : SpatialIndex, ‖(function : H1amb (ball center radius)) index.succ‖ ^ 2
  let poincareConstant := 2 * radius ^ 2 / 3
  have hvalueNorm : 0 ≤ valueNorm := norm_nonneg _
  have hgradientSquare : 0 ≤ gradientSquare := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP : valueNorm ^ 2 ≤ poincareConstant * gradientSquare := ball_poincare center hradius function
  have hlower : ellipticity * gradientSquare ≤ operator.fullBilin (ball center radius) function function := by
    have hbase := operator.toEllipticCoeff.bilin_self_ge function
    have hzero : operator.lowerBilin (ball center radius) function function = 0 := by
      rw [FullEllipticOp.lowerBilin_apply]
      have hb (index : SpatialIndex) : operator.bAct index
          ((function : H1amb (ball center radius)) index.succ) = 0 := by
        apply Lp.ext
        filter_upwards [mulCoeffL_coeFn (operator.b_meas index)
          (ae_restrict_of_ae (operator.b_bdd index))
            ((function : H1amb (ball center radius)) index.succ),
          Lp.coeFn_zero ℝ 2 (volume.restrict (ball center radius))] with point hp hzero
        have hp' : (operator.bAct index
            ((function : H1amb (ball center radius)) index.succ) point : ℝ) = 0 := by
          simpa only [FullEllipticOp.bAct, operator, constantOperator, zero_mul] using hp
        exact hp'.trans hzero.symm
      have hc : operator.cAct ((function : H1amb (ball center radius)) 0) = 0 := by
        apply Lp.ext
        filter_upwards [mulCoeffL_coeFn operator.c_meas (ae_restrict_of_ae operator.c_bdd)
          ((function : H1amb (ball center radius)) 0),
          Lp.coeFn_zero ℝ 2 (volume.restrict (ball center radius))] with point hp hzero
        have hp' : (operator.cAct ((function : H1amb (ball center radius)) 0) point : ℝ) = 0 := by
          simpa only [FullEllipticOp.cAct, operator, constantOperator, zero_mul] using hp
        exact hp'.trans hzero.symm
      simp only [hb, hc, inner_zero_left, Finset.sum_const_zero, add_zero]
    rw [operator.fullBilin_apply, hzero, add_zero]
    exact hbase
  have hupper : operator.fullBilin (ball center radius) function function ≤ ‖source‖ * valueNorm := by
    rw [hsolution function]
    change (∫ point in ball center radius, (source point : ℝ) *
      ((function : H1amb (ball center radius)) 0 point : ℝ)) ≤ _
    rw [← L2.real_inner_eq_integral]
    exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have henergy : ellipticity * gradientSquare ≤ ‖source‖ * valueNorm := hlower.trans hupper
  have hPpositive : 0 < poincareConstant := by dsimp [poincareConstant]; positivity
  have hvalueBound : valueNorm ≤ (poincareConstant / ellipticity) * ‖source‖ := by
    by_cases hzero : valueNorm = 0
    · rw [hzero]
      positivity
    have hvaluePositive : 0 < valueNorm := lt_of_le_of_ne hvalueNorm (Ne.symm hzero)
    have hproduct := mul_le_mul_of_nonneg_left henergy hPpositive.le
    have hPscaled := mul_le_mul_of_nonneg_left hP hellipticity.le
    have hcancel : ellipticity * valueNorm ^ 2 ≤ poincareConstant * ‖source‖ * valueNorm := by
      nlinarith only [hproduct, hPscaled]
    have hcancel' : (ellipticity * valueNorm) * valueNorm ≤
        (poincareConstant * ‖source‖) * valueNorm := by
      nlinarith only [hcancel]
    have h := (mul_le_mul_iff_left₀ hvaluePositive).mp hcancel'
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hellipticity).mpr
    have hquotient : valueNorm * ellipticity ≤ poincareConstant * ‖source‖ := by
      calc
        valueNorm * ellipticity = ellipticity * valueNorm := mul_comm _ _
        _ ≤ poincareConstant * ‖source‖ := h
    convert hquotient using 1 <;> ring
  have hgradientBound : gradientSquare ≤ (poincareConstant / ellipticity ^ 2) * ‖source‖ ^ 2 := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos hellipticity)).mpr
    have hvalueScaled := mul_le_mul_of_nonneg_left hvalueBound (norm_nonneg source)
    have hfirst := mul_le_mul_of_nonneg_left henergy hellipticity.le
    have hsecond := mul_le_mul_of_nonneg_left hvalueScaled hellipticity.le
    have hcancel : ellipticity * (poincareConstant / ellipticity) = poincareConstant :=
      mul_div_cancel₀ _ hellipticity.ne'
    have hfactor : ellipticity * (‖source‖ * ((poincareConstant / ellipticity) * ‖source‖)) =
        poincareConstant * ‖source‖ ^ 2 := by
      field_simp [hellipticity.ne']
    rw [hfactor] at hsecond
    nlinarith only [hfirst, hsecond]
  exact ⟨hvalueBound, hgradientBound⟩

theorem exists_constant_dirichlet_comparison
    (matrix : CovariantTensor) (ellipticity matrixBound : ℝ)
    (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound)
    (hbound : ∀ row column, |matrix row column| ≤ matrixBound)
    (hcoercive : ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ ⟪Elliptic.matrixCLM matrix vector, vector⟫)
    (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (source : L2D (ball center radius)) :
    ∃ function : H01 (ball center radius),
      IsLocalWeakSolution
        (constantOperator matrix ellipticity matrixBound hellipticity hmatrixBound hbound hcoercive)
        (ball center radius) (function : H1amb (ball center radius)) source ∧
      ‖(function : H1amb (ball center radius)) 0‖ ≤
        ((2 * radius ^ 2 / 3) / ellipticity) * ‖source‖ ∧
      (∑ index : SpatialIndex, ‖(function : H1amb (ball center radius)) index.succ‖ ^ 2) ≤
        ((2 * radius ^ 2 / 3) / ellipticity ^ 2) * ‖source‖ ^ 2 := by
  let operator := constantOperator matrix ellipticity matrixBound hellipticity hmatrixBound hbound hcoercive
  have hbase : HasTestPoincare (ball center radius) (2 * radius ^ 2 / 3) := by
    intro test htest
    exact ball_poincare center hradius ⟨htest.testGraph, testGraph_mem_H01 htest⟩
  obtain ⟨hexists, _⟩ := operator.weak_solution_L2_of_nonneg_zeroth (ball center radius)
    (fun _ => Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ => le_rfl) (by positivity) hbase source
  obtain ⟨function, hsolution, _hunique⟩ := hexists
  have hbounds := constant_dirichlet_value_gradient_bounds matrix ellipticity matrixBound
    hellipticity hmatrixBound hbound hcoercive center hradius source function hsolution
  exact ⟨function, isLocalWeakSolution_of_H01 operator function source hsolution, hbounds⟩

end

end JSPPenrose.CompactFlatHessian
