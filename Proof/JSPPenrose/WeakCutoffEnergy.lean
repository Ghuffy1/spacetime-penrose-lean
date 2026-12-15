import JSPPenrose.WeakLocalCordes
import JSPPenrose.ConcentricSecondOrderCutoff
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Quantitative cutoff energy for a local W22 scalar with measurable Cordes coefficients. -/

namespace JSPPenrose.CompactFlatHessian

noncomputable section
set_option maxHeartbeats 1200000

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators Topology
open EllipticPdes EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

def weakFirstSquare (first : SpatialIndex → SpatialPoint → ℝ) (point : SpatialPoint) : ℝ :=
  ∑ row, first row point ^ 2

private theorem coefficient_square_sum_le_eight
    (matrix : CovariantTensor) (defect : ℝ) (hdefect : 0 ≤ defect) (hdefectSmall : defect ≤ 1)
    (hclose : (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      (matrix row column - (1 : CovariantTensor) row column) ^ 2) ≤ defect ^ 2) :
    (∑ row : SpatialIndex, ∑ column : SpatialIndex, matrix row column ^ 2) ≤ 8 := by
  have hentry (row column : SpatialIndex) : matrix row column ^ 2 ≤
      2 * (matrix row column - (1 : CovariantTensor) row column) ^ 2 +
        2 * (1 : CovariantTensor) row column ^ 2 := by
    nlinarith only [sq_nonneg (matrix row column - 2 * (1 : CovariantTensor) row column)]
  have hsum := Finset.sum_le_sum fun row (_ : row ∈ (Finset.univ : Finset SpatialIndex)) =>
    Finset.sum_le_sum fun column (_ : column ∈ (Finset.univ : Finset SpatialIndex)) => hentry row column
  have hidentity : (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      (1 : CovariantTensor) row column ^ 2) = 3 := by
    norm_num [Fin.sum_univ_three, Matrix.one_apply]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [hidentity] at hsum
  have hdefectSquare : defect ^ 2 ≤ 1 := by nlinarith only [hdefect, hdefectSmall]
  nlinarith only [hsum, hclose, hdefectSquare]

private theorem cutoff_error_square_sum
    (cutoff function : SpatialPoint → ℝ) (first : SpatialIndex → SpatialPoint → ℝ)
    (point : SpatialPoint) (firstBound secondBound : ℝ)
    (hfirstBound : 0 ≤ firstBound) (hsecondBound : 0 ≤ secondBound)
    (hfirst : ∀ row, |partialD row cutoff point| ≤ firstBound)
    (hsecond : ∀ row column, |partialD column (partialD row cutoff) point| ≤ secondBound) :
    (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      (partialD column cutoff point * first row point +
        partialD row cutoff point * first column point +
        partialD column (partialD row cutoff) point * function point) ^ 2) ≤
      18 * firstBound ^ 2 * weakFirstSquare first point +
        27 * secondBound ^ 2 * function point ^ 2 := by
  have hfirstSq (row : SpatialIndex) : partialD row cutoff point ^ 2 ≤ firstBound ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hfirstBound).mpr (hfirst row)
  have hsecondSq (row column : SpatialIndex) :
      partialD column (partialD row cutoff) point ^ 2 ≤ secondBound ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hsecondBound).mpr (hsecond row column)
  have hentry (row column : SpatialIndex) :
      (partialD column cutoff point * first row point +
        partialD row cutoff point * first column point +
        partialD column (partialD row cutoff) point * function point) ^ 2 ≤
      3 * (firstBound ^ 2 * first row point ^ 2 + firstBound ^ 2 * first column point ^ 2 +
        secondBound ^ 2 * function point ^ 2) := by
    have hfirstProduct := mul_le_mul_of_nonneg_right (hfirstSq column) (sq_nonneg (first row point))
    have hsecondProduct := mul_le_mul_of_nonneg_right (hfirstSq row) (sq_nonneg (first column point))
    have hlastProduct := mul_le_mul_of_nonneg_right (hsecondSq row column) (sq_nonneg (function point))
    nlinarith only [hfirstProduct, hsecondProduct, hlastProduct,
      sq_nonneg (partialD column cutoff point * first row point -
        partialD row cutoff point * first column point),
      sq_nonneg (partialD column cutoff point * first row point -
        partialD column (partialD row cutoff) point * function point),
      sq_nonneg (partialD row cutoff point * first column point -
        partialD column (partialD row cutoff) point * function point)]
  have hsum := Finset.sum_le_sum fun row (_ : row ∈ (Finset.univ : Finset SpatialIndex)) =>
    Finset.sum_le_sum fun column (_ : column ∈ (Finset.univ : Finset SpatialIndex)) => hentry row column
  have hidentity : (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      3 * (firstBound ^ 2 * first row point ^ 2 + firstBound ^ 2 * first column point ^ 2 +
        secondBound ^ 2 * function point ^ 2)) =
      18 * firstBound ^ 2 * weakFirstSquare first point +
        27 * secondBound ^ 2 * function point ^ 2 := by
    simp only [weakFirstSquare, Fin.sum_univ_three]
    ring
  exact hsum.trans_eq hidentity

theorem cutoff_principal_square_bound
    (coefficient : CovariantTensor) (cutoff function : SpatialPoint → ℝ)
    (first : SpatialIndex → SpatialPoint → ℝ) (point : SpatialPoint)
    (source principal firstBound secondBound defect : ℝ)
    (hfirstBound : 0 ≤ firstBound) (hsecondBound : 0 ≤ secondBound)
    (hcutoff : |cutoff point| ≤ 1)
    (hfirst : ∀ row, |partialD row cutoff point| ≤ firstBound)
    (hsecond : ∀ row column, |partialD column (partialD row cutoff) point| ≤ secondBound)
    (hdefect : 0 ≤ defect) (hdefectSmall : defect ≤ 1)
    (hclose : (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      (coefficient row column - (1 : CovariantTensor) row column) ^ 2) ≤ defect ^ 2)
    (hequation : principal = cutoff point * source - ∑ row : SpatialIndex, ∑ column : SpatialIndex,
      coefficient row column * (partialD column cutoff point * first row point +
        partialD row cutoff point * first column point +
        partialD column (partialD row cutoff) point * function point)) :
    principal ^ 2 ≤ 2 * source ^ 2 + 288 * firstBound ^ 2 * weakFirstSquare first point +
      432 * secondBound ^ 2 * function point ^ 2 := by
  classical
  let errorTensor : CovariantTensor := fun row column =>
    partialD column cutoff point * first row point + partialD row cutoff point * first column point +
      partialD column (partialD row cutoff) point * function point
  have hmatrix := coefficient_square_sum_le_eight coefficient defect hdefect hdefectSmall hclose
  have herror := cutoff_error_square_sum cutoff function first point firstBound secondBound
    hfirstBound hsecondBound hfirst hsecond
  have herrorNonnegative : 0 ≤ ∑ row : SpatialIndex, ∑ column : SpatialIndex,
      errorTensor row column ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcontraction : matrixContraction coefficient errorTensor ^ 2 ≤
      8 * (18 * firstBound ^ 2 * weakFirstSquare first point +
        27 * secondBound ^ 2 * function point ^ 2) := by
    exact (matrix_contraction_sq_le_frobenius coefficient errorTensor).trans
      ((mul_le_mul_of_nonneg_right hmatrix herrorNonnegative).trans
        (mul_le_mul_of_nonneg_left herror (by norm_num)))
  have hcutoffSquare : cutoff point ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hcutoff
  have hsourceProduct := mul_le_mul_of_nonneg_right hcutoffSquare (sq_nonneg source)
  change principal = cutoff point * source - matrixContraction coefficient errorTensor at hequation
  rw [hequation]
  nlinarith only [hsourceProduct, hcontraction,
    sq_nonneg (cutoff point * source + matrixContraction coefficient errorTensor)]

theorem weak_cutoff_energy_bound
    (region : Opens SpatialPoint) (cutoff function source : SpatialPoint → ℝ)
    (first : SpatialIndex → SpatialPoint → ℝ)
    (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hcutoff : ContDiff ℝ (⊤ : ℕ∞) cutoff)
    (hcompact : HasCompactSupport cutoff) (hsupport : tsupport cutoff ⊆ region)
    (hfunction : MemLp function 2 (volume.restrict region))
    (hsource : MemLp source 2 (volume.restrict region))
    (hfirstMem : ∀ row, MemLp (first row) 2 (volume.restrict region))
    (hsecondMem : ∀ row column, MemLp (second row column) 2 (volume.restrict region))
    (hfirst : HasWeakFDerivOn region function (gradCLM first) volume)
    (hsecond : ∀ row, HasWeakFDerivOn region (first row) (gradCLM (second row)) volume)
    (coefficient : TensorField)
    (hcoefficient : ∀ row column, AEStronglyMeasurable
      (fun point => coefficient point row column) (volume.restrict region))
    (defect : ℝ) (hdefect : 0 ≤ defect) (hdefectSmall : defect < 1)
    (hclose : ∀ᵐ point ∂volume.restrict region,
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        (coefficient point row column - (1 : CovariantTensor) row column) ^ 2) ≤ defect ^ 2)
    (hequation : ∀ᵐ point ∂volume.restrict region,
      weakPrincipalValue coefficient second point = source point)
    (firstBound secondBound : ℝ) (hfirstBound : 0 ≤ firstBound) (hsecondBound : 0 ≤ secondBound)
    (hcutoffBound : ∀ point, |cutoff point| ≤ 1)
    (hcutoffFirst : ∀ point row, |partialD row cutoff point| ≤ firstBound)
    (hcutoffSecond : ∀ point row column,
      |partialD column (partialD row cutoff) point| ≤ secondBound) :
    (1 - defect) ^ 2 * (∫ point, weakHessianSquare
      (cutoffSecond cutoff function first second) point) ≤
        2 * (∫ point in (region : Set SpatialPoint), source point ^ 2) +
          288 * firstBound ^ 2 * (∫ point in (region : Set SpatialPoint), weakFirstSquare first point) +
          432 * secondBound ^ 2 * (∫ point in (region : Set SpatialPoint), function point ^ 2) := by
  classical
  let localized := cutoffSecond cutoff function first second
  let extended := localPrincipalExtension region coefficient
  have hlocalizedZero (point : SpatialPoint) (hpoint : point ∉ region) (row column : SpatialIndex) :
      localized row column point = 0 := by
    have hout : point ∉ tsupport cutoff := fun hmem => hpoint (hsupport hmem)
    have hzero : cutoff point = 0 := image_eq_zero_of_notMem_tsupport hout
    have hfirstZero (index : SpatialIndex) : partialD index cutoff point = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem => hout (tsupport_partialD_subset index cutoff hmem)
    have hsecondZero : partialD column (partialD row cutoff) point = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem => hout
        (tsupport_partialD_subset row cutoff (tsupport_partialD_subset column (partialD row cutoff) hmem))
    simp only [localized, cutoffSecond, hzero, hfirstZero, hsecondZero, zero_mul, zero_add]
  have hprincipalZero (point : SpatialPoint) (hpoint : point ∉ region) :
      weakPrincipalValue extended localized point ^ 2 = 0 := by
    simp only [weakPrincipalValue, matrixContraction, hlocalizedZero point hpoint,
      mul_zero, Finset.sum_const_zero, neg_zero, zero_pow two_ne_zero]
  have hpointwise : ∀ᵐ point ∂volume.restrict region,
      weakPrincipalValue extended localized point ^ 2 ≤
        2 * source point ^ 2 + 288 * firstBound ^ 2 * weakFirstSquare first point +
          432 * secondBound ^ 2 * function point ^ 2 := by
    filter_upwards [cutoff_principal_equation region cutoff function source first second coefficient hequation,
      hclose] with point hidentity hcloseAt
    exact cutoff_principal_square_bound (coefficient point) cutoff function first point
      (source point) (weakPrincipalValue extended localized point) firstBound secondBound defect
      hfirstBound hsecondBound (hcutoffBound point) (hcutoffFirst point) (hcutoffSecond point)
      hdefect hdefectSmall.le hcloseAt hidentity
  have hfirstIntegrable : Integrable (weakFirstSquare first) (volume.restrict region) := by
    change Integrable (fun point => ∑ row : SpatialIndex, first row point ^ 2) (volume.restrict region)
    exact integrable_finsetSum _ fun row _ => (hfirstMem row).integrable_sq
  have hmajorant : Integrable (fun point => 2 * source point ^ 2 +
      288 * firstBound ^ 2 * weakFirstSquare first point + 432 * secondBound ^ 2 * function point ^ 2)
      (volume.restrict region) :=
    ((hsource.integrable_sq.const_mul 2).add (hfirstIntegrable.const_mul (288 * firstBound ^ 2))).add
      (hfunction.integrable_sq.const_mul (432 * secondBound ^ 2))
  have hbound : (∫ point, weakPrincipalValue extended localized point ^ 2) ≤
      ∫ point in (region : Set SpatialPoint), 2 * source point ^ 2 +
        288 * firstBound ^ 2 * weakFirstSquare first point + 432 * secondBound ^ 2 * function point ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hprincipalZero]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hmajorant hpointwise
  have henergy := weak_local_cutoff_cordes region cutoff function first second hcutoff hcompact hsupport
    hfunction hfirstMem hsecondMem hfirst hsecond coefficient hcoefficient defect hdefect hdefectSmall hclose
  erw [integral_add ((hsource.integrable_sq.const_mul 2).add
      (hfirstIntegrable.const_mul (288 * firstBound ^ 2)))
      (hfunction.integrable_sq.const_mul (432 * secondBound ^ 2)),
    integral_add (hsource.integrable_sq.const_mul 2) (hfirstIntegrable.const_mul (288 * firstBound ^ 2)),
    integral_const_mul, integral_const_mul, integral_const_mul] at hbound
  exact henergy.trans hbound

theorem exists_weak_local_cordes_energy_constant :
    ∃ constant ≥ (1 : ℝ), ∀ (center : SpatialPoint) {inner outer : ℝ},
      0 ≤ inner → inner < outer →
      ∀ (function source : SpatialPoint → ℝ)
        (first : SpatialIndex → SpatialPoint → ℝ)
        (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ),
        MemLp function 2 (volume.restrict (Metric.ball center outer)) →
        MemLp source 2 (volume.restrict (Metric.ball center outer)) →
        (∀ row, MemLp (first row) 2 (volume.restrict (Metric.ball center outer))) →
        (∀ row column, MemLp (second row column) 2 (volume.restrict (Metric.ball center outer))) →
        HasWeakFDerivOn ⟨Metric.ball center outer, Metric.isOpen_ball⟩
          function (gradCLM first) volume →
        (∀ row, HasWeakFDerivOn ⟨Metric.ball center outer, Metric.isOpen_ball⟩
          (first row) (gradCLM (second row)) volume) →
        ∀ coefficient : TensorField,
          (∀ row column, AEStronglyMeasurable (fun point => coefficient point row column)
            (volume.restrict (Metric.ball center outer))) →
        ∀ defect : ℝ, 0 ≤ defect → defect < 1 →
          (∀ᵐ point ∂volume.restrict (Metric.ball center outer),
            (∑ row : SpatialIndex, ∑ column : SpatialIndex,
              (coefficient point row column - (1 : CovariantTensor) row column) ^ 2) ≤ defect ^ 2) →
          (∀ᵐ point ∂volume.restrict (Metric.ball center outer),
            weakPrincipalValue coefficient second point = source point) →
          (1 - defect) ^ 2 * (∫ point in Metric.ball center inner, weakHessianSquare second point) ≤
            2 * (∫ point in Metric.ball center outer, source point ^ 2) +
              1152 * constant ^ 2 / (outer - inner) ^ 2 *
                (∫ point in Metric.ball center outer, weakFirstSquare first point) +
              6912 * constant ^ 2 / (outer - inner) ^ 4 *
                (∫ point in Metric.ball center outer, function point ^ 2) := by
  obtain ⟨constant, hconstant, hcutoffs⟩ := exists_concentric_second_order_cutoff
  refine ⟨constant, hconstant, ?_⟩
  intro center inner outer hinner hradii function source first second
    hfunction hsource hfirstMem hsecondMem hfirst hsecond coefficient hcoefficient
    defect hdefect hdefectSmall hclose hequation
  let middle := (inner + outer) / 2
  have hmiddle : inner < middle := by dsimp only [middle]; linarith
  have houter : middle < outer := by dsimp only [middle]; linarith
  have hgap : 0 < outer - inner := sub_pos.mpr hradii
  have hmiddleGap : middle - inner = (outer - inner) / 2 := by dsimp only [middle]; ring
  obtain ⟨cutoff, hcutoff, hcompact, hsupport, hplateau, hbounded, hcutoffFirst, hcutoffSecond⟩ :=
    hcutoffs center hinner hmiddle
  let region : Opens SpatialPoint := ⟨Metric.ball center outer, Metric.isOpen_ball⟩
  let plateau : Opens SpatialPoint := ⟨Metric.ball center inner, Metric.isOpen_ball⟩
  have hsupportRegion : tsupport cutoff ⊆ region :=
    hsupport.trans (Metric.closedBall_subset_ball houter)
  have hfirstBound : 0 ≤ constant / (middle - inner) :=
    div_nonneg (zero_le_one.trans hconstant) (sub_pos.mpr hmiddle).le
  have hsecondBound : 0 ≤ constant / (middle - inner) ^ 2 :=
    div_nonneg (zero_le_one.trans hconstant) (sq_nonneg _)
  have hlocalized := weak_cutoff_energy_bound region cutoff function source first second
    hcutoff hcompact hsupportRegion hfunction hsource hfirstMem hsecondMem hfirst hsecond
    coefficient hcoefficient defect hdefect hdefectSmall hclose hequation
    (constant / (middle - inner)) (constant / (middle - inner) ^ 2)
    hfirstBound hsecondBound hbounded hcutoffFirst
    (fun point row column => hcutoffSecond point column row)
  have hglobal := cutoff_global_weak_hessian region cutoff function first second hcutoff hcompact
    hsupportRegion hfunction hfirstMem hsecondMem hfirst hsecond
  have hplateauValue : ∀ point ∈ plateau, cutoff point = 1 := fun point hpoint =>
    (hplateau point (Metric.ball_subset_closedBall hpoint)).self_of_nhds
  have hinnerEnergy := hessian_energy_on_plateau_le_cutoff_energy cutoff function first second
    plateau hplateauValue hglobal.2.2.2.1
  have henergy := (mul_le_mul_of_nonneg_left hinnerEnergy (sq_nonneg (1 - defect))).trans hlocalized
  change (1 - defect) ^ 2 * (∫ point in Metric.ball center inner, weakHessianSquare second point) ≤
    2 * (∫ point in Metric.ball center outer, source point ^ 2) +
      288 * (constant / (middle - inner)) ^ 2 *
        (∫ point in Metric.ball center outer, weakFirstSquare first point) +
      432 * (constant / (middle - inner) ^ 2) ^ 2 *
        (∫ point in Metric.ball center outer, function point ^ 2) at henergy
  have hfirstCoefficient : 288 * (constant / (middle - inner)) ^ 2 =
      1152 * constant ^ 2 / (outer - inner) ^ 2 := by
    rw [hmiddleGap]
    field_simp [hgap.ne']
    ring
  have hsecondCoefficient : 432 * (constant / (middle - inner) ^ 2) ^ 2 =
      6912 * constant ^ 2 / (outer - inner) ^ 4 := by
    rw [hmiddleGap]
    field_simp [hgap.ne']
    ring
  rwa [hfirstCoefficient, hsecondCoefficient] at henergy

end

end JSPPenrose.CompactFlatHessian
