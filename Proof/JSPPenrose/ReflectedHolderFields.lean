module

public import JSPPenrose.HolderReflection
public import JSPPenrose.EllipticCoordinateOperator
public import EllipticPdes.Form.DivFormEuclidean

/-!
Holder bounds for reflected matrix entries and vector components on a
closed ball. Odd entries use their zero trace on the flat face. The
matrix operator bound follows from the existing entrywise norm estimate.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Metric Set
open scoped BigOperators Topology NNReal ENNReal Matrix.Norms.Elementwise

namespace JSPPenrose.NeumannReflection

private theorem holder_of_real_norm_bound
    {E F : Type*} [PseudoMetricSpace E] [SeminormedAddCommGroup F]
    {region : Set E} {function : E → F} {constant exponent : ℝ≥0}
    (hbound : ∀ first ∈ region, ∀ second ∈ region,
      ‖function first - function second‖ ≤
        (constant : ℝ) * dist first second ^ (exponent : ℝ)) :
    HolderOnWith constant exponent function region := by
  intro first hfirst second hsecond
  calc
    edist (function first) (function second) =
        ENNReal.ofReal ‖function first - function second‖ := by
      rw [edist_dist, dist_eq_norm]
    _ ≤ ENNReal.ofReal ((constant : ℝ) * dist first second ^ (exponent : ℝ)) :=
      ENNReal.ofReal_le_ofReal (hbound first hfirst second hsecond)
    _ = (constant : ℝ≥0∞) * edist first second ^ (exponent : ℝ) := by
      rw [ENNReal.ofReal_mul constant.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg exponent.coe_nonneg]

theorem signedExtension_holderOn_closedBall
    {dimension : ℕ} (normal : Fin dimension) (base : CoordinateSpace dimension)
    (hbase : base normal = 0) (radius sign : ℝ) (hsign : sign = 1 ∨ sign = -1)
    {function : CoordinateSpace dimension → ℝ} {constant exponent : ℝ≥0}
    (hholder : HolderOnWith constant exponent function
      (closedBall base radius ∩ {point | 0 ≤ point normal}))
    (htrace : sign = -1 → ∀ point ∈ closedBall base radius,
      point normal = 0 → function point = 0) :
    HolderOnWith (2 * constant) exponent (signedExtension normal sign function)
      (closedBall base radius) := by
  rcases hsign with rfl | rfl
  · have heven := evenExtension_holderOn_closedBall normal base hbase radius hholder
    apply holder_of_real_norm_bound
    intro first hfirst second hsecond
    have hbound := heven.dist_le hfirst hsecond
    simp only [evenExtension, Real.dist_eq] at hbound
    rw [Real.norm_eq_abs]
    have hpower : 0 ≤ dist first second ^ (exponent : ℝ) := Real.rpow_nonneg dist_nonneg _
    have hconstant : (constant : ℝ) ≤ 2 * (constant : ℝ) := by nlinarith [constant.coe_nonneg]
    exact hbound.trans (by
      simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using
        mul_le_mul_of_nonneg_right hconstant hpower)
  · exact oddExtension_holderOn_closedBall normal base hbase radius hholder (htrace rfl)

theorem reflectedMatrix_entry_holderOn_closedBall
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (matrix : TensorField) {constant exponent : ℝ≥0}
    (hholder : ∀ row column, HolderOnWith constant exponent
      (fun point => matrix point row column)
      (closedBall base radius ∩ {point | 0 ≤ point normal}))
    (htrace : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point ∈ closedBall base radius, point normal = 0 → matrix point row column = 0)
    (row column : SpatialIndex) :
    HolderOnWith (2 * constant) exponent
      (fun point => reflectedMatrix normal matrix point row column) (closedBall base radius) := by
  refine signedExtension_holderOn_closedBall normal base hbase radius
    (reflectionSign normal row * reflectionSign normal column) ?_ (hholder row column) ?_
  · by_cases hrow : row = normal <;> by_cases hcolumn : column = normal <;>
      simp [reflectionSign, hrow, hcolumn]
  · intro hnegative point hpoint hzero
    refine htrace row column ?_ point hpoint hzero
    intro hequal
    by_cases hrow : row = normal
    · have hcolumn : column = normal := hequal.mp hrow
      norm_num [reflectionSign, hrow, hcolumn] at hnegative
    · have hcolumn : column ≠ normal := fun h => hrow (hequal.mpr h)
      norm_num [reflectionSign, hrow, hcolumn] at hnegative

theorem reflectedMatrix_operator_holderOn_closedBall
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (matrix : TensorField) {constant exponent : ℝ≥0}
    (hholder : ∀ row column, HolderOnWith constant exponent
      (fun point => matrix point row column)
      (closedBall base radius ∩ {point | 0 ≤ point normal}))
    (htrace : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point ∈ closedBall base radius, point normal = 0 → matrix point row column = 0) :
    HolderOnWith (6 * constant) exponent
      (fun point => Elliptic.matrixCLM (reflectedMatrix normal matrix point))
      (closedBall base radius) := by
  apply holder_of_real_norm_bound
  intro first hfirst second hsecond
  have hentries := fun row column =>
    (reflectedMatrix_entry_holderOn_closedBall normal base hbase radius matrix hholder htrace
      row column).dist_le hfirst hsecond
  have hlinear : Elliptic.matrixCLM (reflectedMatrix normal matrix first) -
      Elliptic.matrixCLM (reflectedMatrix normal matrix second) =
      Elliptic.matrixCLM (reflectedMatrix normal matrix first - reflectedMatrix normal matrix second) :=
    (map_sub (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)) _ _).symm
  rw [hlinear]
  have hbound := EllipticPdes.DivForm.norm_toEuclideanCLM_le
    (M := reflectedMatrix normal matrix first - reflectedMatrix normal matrix second)
    (mul_nonneg (show (0 : ℝ) ≤ 2 * (constant : ℝ) by positivity)
      (Real.rpow_nonneg dist_nonneg (exponent : ℝ)))
    (fun row column => by
      simpa only [Pi.sub_apply, Real.dist_eq, NNReal.coe_mul, NNReal.coe_ofNat]
        using hentries row column)
  calc
    _ ≤ (3 : ℝ) * (2 * (constant : ℝ) * dist first second ^ (exponent : ℝ)) := hbound
    _ = ((6 * constant : ℝ≥0) : ℝ) * dist first second ^ (exponent : ℝ) := by
      simp only [NNReal.coe_mul, NNReal.coe_ofNat]
      ring

theorem gradientExtension_vector_holderOn_closedBall
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (field : SpatialPoint → SpatialPoint) {constant exponent : ℝ≥0}
    (hholder : ∀ index, HolderOnWith constant exponent (fun point => field point index)
      (closedBall base radius ∩ {point | 0 ≤ point normal}))
    (htrace : ∀ point ∈ closedBall base radius, point normal = 0 → field point normal = 0) :
    HolderOnWith (6 * constant) exponent
      (fun point => WithLp.toLp 2 (fun index =>
        gradientExtension normal (fun index point => field point index) index point))
      (closedBall base radius) := by
  let extended : SpatialPoint → SpatialPoint := fun point => WithLp.toLp 2 (fun index =>
    gradientExtension normal (fun index point => field point index) index point)
  have hentries (index : SpatialIndex) : HolderOnWith (2 * constant) exponent
      (fun point => extended point index) (closedBall base radius) := by
    refine signedExtension_holderOn_closedBall normal base hbase radius
      (reflectionSign normal index) ?_ (hholder index) ?_
    · by_cases hindex : index = normal <;> simp [reflectionSign, hindex]
    · intro hnegative point hpoint hzero
      have hindex : index = normal := by
        by_contra hne
        norm_num [reflectionSign, hne] at hnegative
      simpa only [hindex] using htrace point hpoint hzero
  apply holder_of_real_norm_bound
  intro first hfirst second hsecond
  change ‖extended first - extended second‖ ≤ _
  have hdecomposition : extended first - extended second =
      ∑ index : SpatialIndex, EuclideanSpace.single index
        (extended first index - extended second index) := by
    ext index
    simp [Finset.sum_apply, PiLp.sub_apply, PiLp.single_apply]
  calc
    ‖extended first - extended second‖ =
        ‖∑ index : SpatialIndex, EuclideanSpace.single index
          (extended first index - extended second index)‖ := congrArg norm hdecomposition
    _ ≤ ∑ index : SpatialIndex,
        ‖EuclideanSpace.single index (extended first index - extended second index)‖ := norm_sum_le _ _
    _ = ∑ index : SpatialIndex, |extended first index - extended second index| := by
      simp only [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]
    _ ≤ ∑ _index : SpatialIndex, ((2 * constant : ℝ≥0) : ℝ) *
        dist first second ^ (exponent : ℝ) := by
      apply Finset.sum_le_sum
      intro index _
      simpa only [Real.dist_eq] using (hentries index).dist_le hfirst hsecond
    _ = ((6 * constant : ℝ≥0) : ℝ) * dist first second ^ (exponent : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        NNReal.coe_mul, NNReal.coe_ofNat]
      ring

end JSPPenrose.NeumannReflection
