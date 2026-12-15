module

public import JSPPenrose.AxialSchurBounds
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FunProp

/-!
The explicit transverse factors are uniformly Lipschitz on bounded
positive matrix sets, including zero axial weight. Their denominators
stay positive because the transverse Schur block has a uniform floor.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AxialSchur

noncomputable section

open Set Matrix Metric
open scoped BigOperators ContDiff Topology NNReal Matrix Matrix.Norms.Elementwise

local notation "E" => EuclideanSpace ℝ (Fin 3)

def matrixWindow (lower upper : ℝ) : Set Matrix3 :=
  {matrix | matrix.IsHermitian ∧
    (∀ vector : Vector3, lower * (vector ⬝ᵥ vector) ≤ vector ⬝ᵥ (matrix *ᵥ vector)) ∧
    ∀ row col, |matrix row col| ≤ upper}

def transverseFactorPair (point : Matrix3 × ℝ) : E × E :=
  let matrix := modifiedMatrix point.1 point.2
  (WithLp.toLp 2 (firstColumn matrix), WithLp.toLp 2 (secondColumn matrix))

private theorem window_posDef {lower upper : ℝ} (hlower : 0 < lower)
    {matrix : Matrix3} (hmatrix : matrix ∈ matrixWindow lower upper) : matrix.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hmatrix.1
  intro vector hvector
  have hnorm : 0 < vector ⬝ᵥ vector := by
    simpa only [star_trivial] using Matrix.dotProduct_star_self_pos_iff.mpr hvector
  simpa only [star_trivial] using (mul_pos hlower hnorm).trans_le (hmatrix.2.1 vector)

private theorem window_isCompact (lower upper : ℝ) (hupper : 0 ≤ upper) :
    IsCompact (matrixWindow lower upper) := by
  have hclosed : IsClosed (matrixWindow lower upper) := by
    simp only [matrixWindow, Set.ofPred_and, Set.ofPred_forall]
    refine Matrix.isClosed_setOfPred_isHermitian.inter (IsClosed.inter ?_ ?_)
    · refine isClosed_iInter fun vector => isClosed_le continuous_const ?_
      change Continuous (fun matrix : Matrix3 => ∑ row, vector row * ∑ col, matrix row col * vector col)
      fun_prop
    · exact isClosed_iInter fun row => isClosed_iInter fun col =>
        isClosed_le (by fun_prop) continuous_const
  have hbounded : Bornology.IsBounded (matrixWindow lower upper) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨upper, fun matrix hmatrix => ?_⟩
    exact (Matrix.norm_le_iff hupper).mpr fun row col => by
      simpa only [Real.norm_eq_abs] using hmatrix.2.2 row col
  exact isCompact_of_isClosed_isBounded hclosed hbounded

private theorem window_convex (lower upper : ℝ) : Convex ℝ (matrixWindow lower upper) := by
  apply convex_iff_add_mem.mpr
  intro first hfirst second hsecond a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.IsHermitian.ext
    intro row col
    have hf : first col row = first row col := by
      simpa only [star_trivial] using hfirst.1.apply row col
    have hs : second col row = second row col := by
      simpa only [star_trivial] using hsecond.1.apply row col
    change a * first col row + b * second col row = a * first row col + b * second row col
    rw [hf, hs]
  · intro vector
    have hf := mul_le_mul_of_nonneg_left (hfirst.2.1 vector) ha
    have hs := mul_le_mul_of_nonneg_left (hsecond.2.1 vector) hb
    have hcombined : a * (lower * (vector ⬝ᵥ vector)) +
        b * (lower * (vector ⬝ᵥ vector)) = lower * (vector ⬝ᵥ vector) := by
      rw [← add_mul, hab, one_mul]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    linarith only [hf, hs, hcombined]
  · intro row col
    change |a * first row col + b * second row col| ≤ upper
    calc
      _ ≤ |a * first row col| + |b * second row col| := abs_add_le _ _
      _ = a * |first row col| + b * |second row col| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * upper + b * upper :=
        add_le_add (mul_le_mul_of_nonneg_left (hfirst.2.2 row col) ha)
          (mul_le_mul_of_nonneg_left (hsecond.2.2 row col) hb)
      _ = upper := by rw [← add_mul, hab, one_mul]

private theorem window_transverse_floor {lower upper : ℝ} (hlower : 0 < lower)
    {matrix : Matrix3} (hmatrix : matrix ∈ matrixWindow lower upper)
    {weight : ℝ} (hweight : 0 ≤ weight) (vector : Fin 2 → ℝ) :
    lower * (vector ⬝ᵥ vector) ≤
      vector ⬝ᵥ (transverseBlock (modifiedMatrix matrix weight) *ᵥ vector) := by
  let pairing := matrix 0 1 * vector 0 + matrix 0 2 * vector 1
  let completion : Vector3 := ![-pairing / matrix 0 0, vector 0, vector 1]
  have hpositive := window_posDef hlower hmatrix
  have hdiagonal : 0 < matrix 0 0 := hpositive.diag_pos
  have hsymmetric (row col : Fin 3) : matrix col row = matrix row col := by
    simpa only [star_trivial] using hmatrix.1.apply row col
  have hnorm : vector ⬝ᵥ vector ≤ completion ⬝ᵥ completion := by
    simp [completion, dotProduct, Fin.sum_univ_succ]
    nlinarith [sq_nonneg (-pairing / matrix 0 0)]
  have hformula :
      vector ⬝ᵥ (transverseBlock (modifiedMatrix matrix weight) *ᵥ vector) =
        completion ⬝ᵥ (matrix *ᵥ completion) + weight / matrix 0 0 * pairing ^ 2 := by
    simp [completion, transverseBlock, modifiedMatrix, pairing, dotProduct,
      Matrix.mulVec, Matrix.submatrix, Matrix.col_apply, Matrix.vecMulVec,
      Fin.sum_univ_succ, hsymmetric 0 1, hsymmetric 0 2, hsymmetric 1 2]
    field_simp [hdiagonal.ne']
    ring
  rw [hformula]
  exact (mul_le_mul_of_nonneg_left hnorm hlower.le).trans
    ((hmatrix.2.1 completion).trans (le_add_of_nonneg_right
      (mul_nonneg (div_nonneg hweight hdiagonal.le) (sq_nonneg pairing))))

private theorem transverse_roots {lower upper : ℝ} (hlower : 0 < lower)
    {matrix : Matrix3} (hmatrix : matrix ∈ matrixWindow lower upper)
    {weight : ℝ} (hweight : 0 ≤ weight) :
    let modified := modifiedMatrix matrix weight
    0 < modified 1 1 ∧
      0 < modified 2 2 - (modified 1 2 / Real.sqrt (modified 1 1)) ^ 2 := by
  let modified := modifiedMatrix matrix weight
  have hsym (row col : Fin 3) : modified col row = modified row col := by
    have hmatrixSym : matrix col row = matrix row col := by
      simpa only [star_trivial] using hmatrix.1.apply row col
    change matrix col row - ((1 - weight) / matrix 0 0) * (matrix col 0 * matrix row 0) =
      matrix row col - ((1 - weight) / matrix 0 0) * (matrix row 0 * matrix col 0)
    rw [hmatrixSym]
    ring
  have hfirstBound := window_transverse_floor hlower hmatrix hweight (![1, 0] : Fin 2 → ℝ)
  have hfirst : 0 < modified 1 1 := by
    have : lower ≤ modified 1 1 := by
      simpa [transverseBlock, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, modified] using hfirstBound
    exact hlower.trans_le this
  let root := Real.sqrt (modified 1 1)
  let ratio := modified 1 2 / root
  have hroot : 0 < root := Real.sqrt_pos.mpr hfirst
  have hrootSquare : root ^ 2 = modified 1 1 := Real.sq_sqrt hfirst.le
  have hratio : root * ratio = modified 1 2 := by
    dsimp only [ratio]
    field_simp [hroot.ne']
  have hbound := window_transverse_floor hlower hmatrix hweight (![-ratio, root] : Fin 2 → ℝ)
  have hpositive : 0 < (![-ratio, root] : Fin 2 → ℝ) ⬝ᵥ
      (transverseBlock modified *ᵥ ![-ratio, root]) := by
    apply lt_of_lt_of_le _ hbound
    apply mul_pos hlower
    simp [dotProduct, Fin.sum_univ_succ]
    nlinarith [sq_pos_of_pos hroot, sq_nonneg ratio]
  have hequal : (![-ratio, root] : Fin 2 → ℝ) ⬝ᵥ
      (transverseBlock modified *ᵥ ![-ratio, root]) =
        root ^ 2 * (modified 2 2 - ratio ^ 2) := by
    calc
      _ = (-ratio) * (modified 1 1 * (-ratio) + modified 1 2 * root) +
          root * (modified 2 1 * (-ratio) + modified 2 2 * root) := by
        simp [transverseBlock, dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
      _ = _ := by rw [hsym 1 2, ← hrootSquare, ← hratio]; ring
  rw [hequal] at hpositive
  exact ⟨hfirst, (mul_pos_iff_of_pos_left (sq_pos_of_pos hroot)).mp hpositive⟩

private theorem factorPair_contDiffAt {lower upper : ℝ} (hlower : 0 < lower)
    {matrix : Matrix3} (hmatrix : matrix ∈ matrixWindow lower upper)
    {weight : ℝ} (hweight : 0 ≤ weight) :
    ContDiffAt ℝ 1 transverseFactorPair (matrix, weight) := by
  have hmatrixPositive := window_posDef hlower hmatrix
  have hmatrix00 : matrix 0 0 ≠ 0 := hmatrixPositive.diag_pos.ne'
  have hmodified : ContDiffAt ℝ 1 (fun point : Matrix3 × ℝ => modifiedMatrix point.1 point.2)
      (matrix, weight) := by
    apply contDiffAt_pi.mpr
    intro row
    apply contDiffAt_pi.mpr
    intro col
    change ContDiffAt ℝ 1 (fun point : Matrix3 × ℝ =>
      point.1 row col - ((1 - point.2) / point.1 0 0) * (point.1 row 0 * point.1 col 0)) _
    apply ContDiffAt.sub
    · fun_prop
    · apply ContDiffAt.mul
      · exact (contDiffAt_const.sub contDiffAt_snd).div (by fun_prop) hmatrix00
      · fun_prop
  have hentry (row col : Fin 3) : ContDiffAt ℝ 1
      (fun point : Matrix3 × ℝ => modifiedMatrix point.1 point.2 row col) (matrix, weight) :=
    contDiffAt_pi.mp (contDiffAt_pi.mp hmodified row) col
  have hroots := transverse_roots hlower hmatrix hweight
  have hfirst : ContDiffAt ℝ 1
      (fun point : Matrix3 × ℝ => Real.sqrt (modifiedMatrix point.1 point.2 1 1))
        (matrix, weight) := (hentry 1 1).sqrt hroots.1.ne'
  have hfirstNonzero : Real.sqrt (modifiedMatrix matrix weight 1 1) ≠ 0 :=
    (Real.sqrt_pos.mpr hroots.1).ne'
  have hratio := (hentry 1 2).div hfirst hfirstNonzero
  have hsecond := ((hentry 2 2).sub (hratio.pow 2)).sqrt hroots.2.ne'
  have hsecondNonzero : Real.sqrt (modifiedMatrix matrix weight 2 2 -
      (modifiedMatrix matrix weight 1 2 / Real.sqrt (modifiedMatrix matrix weight 1 1)) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hroots.2).ne'
  apply ContDiffAt.prodMk
  · apply (contDiffAt_piLp 2).mpr
    intro index
    fin_cases index
    · exact (hentry 0 1).div hfirst hfirstNonzero
    · exact hfirst
    · exact hratio
  · apply (contDiffAt_piLp 2).mpr
    intro index
    fin_cases index
    · exact ((hentry 0 2).sub (((hentry 0 1).div hfirst hfirstNonzero).mul hratio)).div
        hsecond hsecondNonzero
    · exact contDiffAt_const
    · exact hsecond

theorem exists_factorPair_lipschitz (lower upper : ℝ) (hlower : 0 < lower)
    (hupper : 0 ≤ upper) :
    ∃ constant : ℝ≥0, LipschitzOnWith constant transverseFactorPair
      (matrixWindow lower upper ×ˢ Icc (0 : ℝ) 1) := by
  have hsmooth : ContDiffOn ℝ 1 transverseFactorPair
      (matrixWindow lower upper ×ˢ Icc (0 : ℝ) 1) := by
    intro point hpoint
    exact (factorPair_contDiffAt hlower hpoint.1 hpoint.2.1).contDiffWithinAt
  exact hsmooth.exists_lipschitzOnWith (by norm_num)
    ((window_convex lower upper).prod (convex_Icc 0 1))
    ((window_isCompact lower upper hupper).prod isCompact_Icc)

theorem quadratic_bounds_mem_window (lower upper : ℝ) (hlower : 0 < lower)
    (hupper : 0 ≤ upper) {matrix : Matrix3} (hsymmetric : matrix.IsHermitian)
    (hlowerBound : ∀ vector : Vector3,
      lower * (vector ⬝ᵥ vector) ≤ vector ⬝ᵥ (matrix *ᵥ vector))
    (hupperBound : ∀ vector : Vector3,
      vector ⬝ᵥ (matrix *ᵥ vector) ≤ upper * (vector ⬝ᵥ vector)) :
    matrix ∈ matrixWindow lower upper := by
  have hpositive : matrix.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos hsymmetric
    intro vector hvector
    have hnorm : 0 < vector ⬝ᵥ vector := by
      simpa only [star_trivial] using Matrix.dotProduct_star_self_pos_iff.mpr hvector
    simpa only [star_trivial] using (mul_pos hlower hnorm).trans_le (hlowerBound vector)
  refine ⟨hsymmetric, hlowerBound, fun row col => ?_⟩
  have hrow : matrix row row ≤ upper := by
    simpa [Matrix.mulVec_single_one, Matrix.col_apply] using hupperBound (Pi.single row 1)
  have hcol : matrix col col ≤ upper := by
    simpa [Matrix.mulVec_single_one, Matrix.col_apply] using hupperBound (Pi.single col 1)
  have hcs : matrix row col ^ 2 ≤ matrix row row * matrix col col := by
    simpa [pow_two, Matrix.mulVec_single_one, Matrix.col_apply] using
      hpositive.star_dotProduct_mulVec_mul_le (Pi.single row 1) (Pi.single col 1)
  have hproduct := mul_le_mul hrow hcol hpositive.diag_pos.le hupper
  have hsquare : |matrix row col| ^ 2 ≤ upper ^ 2 := by
    rw [sq_abs, pow_two upper]
    exact hcs.trans hproduct
  exact (sq_le_sq₀ (abs_nonneg _) hupper).mp hsquare

theorem exists_columns_uniform_bound (lower upper : ℝ) (hlower : 0 < lower)
    (hupper : 0 ≤ upper) :
    ∃ constant : ℝ≥0, ∀ first second : Matrix3,
      first.IsHermitian → second.IsHermitian →
      (∀ vector : Vector3, lower * (vector ⬝ᵥ vector) ≤ vector ⬝ᵥ (first *ᵥ vector)) →
      (∀ vector : Vector3, vector ⬝ᵥ (first *ᵥ vector) ≤ upper * (vector ⬝ᵥ vector)) →
      (∀ vector : Vector3, lower * (vector ⬝ᵥ vector) ≤ vector ⬝ᵥ (second *ᵥ vector)) →
      (∀ vector : Vector3, vector ⬝ᵥ (second *ᵥ vector) ≤ upper * (vector ⬝ᵥ vector)) →
      ∀ weight ∈ Icc (0 : ℝ) 1, ∀ weight' ∈ Icc (0 : ℝ) 1,
      max
        ‖WithLp.toLp 2 (firstColumn (modifiedMatrix first weight)) -
          WithLp.toLp 2 (firstColumn (modifiedMatrix second weight'))‖
        ‖WithLp.toLp 2 (secondColumn (modifiedMatrix first weight)) -
          WithLp.toLp 2 (secondColumn (modifiedMatrix second weight'))‖ ≤
        constant * (‖first - second‖ + |weight - weight'|) := by
  obtain ⟨constant, hconstant⟩ := exists_factorPair_lipschitz lower upper hlower hupper
  refine ⟨constant, ?_⟩
  intro first second hfirst hsecond hfirstLower hfirstUpper hsecondLower hsecondUpper weight hweight weight' hweight'
  have hfirstWindow := quadratic_bounds_mem_window lower upper hlower hupper hfirst hfirstLower hfirstUpper
  have hsecondWindow := quadratic_bounds_mem_window lower upper hlower hupper hsecond hsecondLower hsecondUpper
  have hbound := hconstant.dist_le_mul (first, weight) ⟨hfirstWindow, hweight⟩
    (second, weight') ⟨hsecondWindow, hweight'⟩
  simp only [dist_eq_norm, transverseFactorPair, Prod.norm_def,
    Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))) (show (0 : ℝ) ≤ constant from constant.2))

end

end JSPPenrose.AxialSchur
