module

public import JSPPenrose.WarpedGraphScalarCurvature
public import JSPPenrose.WarpedGraphRicciMomentum

/-!
The actual variable-lapse graph scalar identity in the original metric.
-/

@[expose] public section

set_option maxHeartbeats 3200000

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.WarpedGraph

noncomputable section

open Matrix
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

private theorem auxiliary_square_difference
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) :
    tensorNormSq base (auxiliaryTensor base lapse function) point -
        tensorTrace base (auxiliaryTensor base lapse function) point ^ 2 =
      (tensorNormSq base (unnormalizedTensor base lapse function) point -
        tensorTrace base (unnormalizedTensor base lapse function) point ^ 2) /
          denominator base lapse function point := by
  have hweight := (weight_pos base lapse function hpositive).ne'
  have hsquare : weight base lapse function point ^ 2 = denominator base lapse function point :=
    Real.sq_sqrt (denominator_pos base lapse function hpositive).le
  rw [auxiliaryTensor_eq_normalized_unnormalizedTensor]
  have htrace : tensorTrace base (fun other => -(weight base lapse function other)⁻¹ •
      unnormalizedTensor base lapse function other) point =
      -(weight base lapse function point)⁻¹ * tensorTrace base (unnormalizedTensor base lapse function) point := by
    simp only [tensorTrace, Matrix.smul_apply, smul_eq_mul]
    calc
      _ = ∑ first, ∑ second, -(weight base lapse function point)⁻¹ *
          ((base point)⁻¹ first second * unnormalizedTensor base lapse function point first second) := by
        apply Finset.sum_congr rfl
        intro first _
        apply Finset.sum_congr rfl
        intro second _
        ring
      _ = _ := by simp only [Finset.mul_sum]
  have hnorm : tensorNormSq base (fun other => -(weight base lapse function other)⁻¹ •
      unnormalizedTensor base lapse function other) point =
      (weight base lapse function point)⁻¹ ^ 2 * tensorNormSq base (unnormalizedTensor base lapse function) point := by
    simp only [tensorNormSq, Matrix.smul_apply, smul_eq_mul]
    calc
      _ = ∑ first, ∑ second, ∑ third, ∑ fourth,
          (weight base lapse function point)⁻¹ ^ 2 *
            ((base point)⁻¹ first third * (base point)⁻¹ second fourth *
              unnormalizedTensor base lapse function point first second *
              unnormalizedTensor base lapse function point third fourth) := by
        apply Finset.sum_congr rfl
        intro first _
        apply Finset.sum_congr rfl
        intro second _
        apply Finset.sum_congr rfl
        intro third _
        apply Finset.sum_congr rfl
        intro fourth _
        ring
      _ = _ := by simp only [Finset.mul_sum]
  rw [htrace, hnorm]
  calc
    _ = (weight base lapse function point)⁻¹ ^ 2 *
        (tensorNormSq base (unnormalizedTensor base lapse function) point -
          tensorTrace base (unnormalizedTensor base lapse function) point ^ 2) := by ring
    _ = _ := by rw [inv_pow, hsquare, div_eq_mul_inv]; ring

private theorem momentum_pairing
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row))
    (hbase : ContDiffAt ℝ 2 base point) (hlapse : ContDiffAt ℝ 2 lapse point)
    (hfunction : ContDiffAt ℝ 3 function point) :
    (∑ index, (lapse point / weight base lapse function point * coordinateGradient base function point index) *
      momentumDensity base (auxiliaryTensor base lapse function) point index) =
      -(lapse point ^ 2 / denominator base lapse function point) *
        (∑ first, ∑ second, coordinateGradient base function point first *
          coordinateGradient base function point second * coordinateRicci base point first second) +
      (lapse point / denominator base lapse function point) *
        (coordinateGradient base function point ⬝ᵥ
            (coordinateHessian base lapse point *ᵥ coordinateGradient base function point) -
          gradientPairing base function function point * tensorTrace base (coordinateHessian base lapse) point) +
      (lapse point ^ 2 / denominator base lapse function point ^ 2) *
        (((unnormalizedTensor base lapse function point *ᵥ coordinateGradient base function point) ⬝ᵥ
          ((base point)⁻¹ *ᵥ (unnormalizedTensor base lapse function point *ᵥ coordinateGradient base function point))) -
          (tensorTrace base (unnormalizedTensor base lapse function) point + gradientPairing base lapse function point) *
            (coordinateGradient base function point ⬝ᵥ
              (unnormalizedTensor base lapse function point *ᵥ coordinateGradient base function point)) +
          tensorTrace base (unnormalizedTensor base lapse function) point *
            gradientPairing base lapse function point * gradientPairing base function function point) := by
  let raised := coordinateGradient base function point
  let tensor := unnormalizedTensor base lapse function point
  let weightValue := weight base lapse function point
  let denominatorValue := denominator base lapse function point
  let trace := tensorTrace base (unnormalizedTensor base lapse function) point
  let pairing := gradientPairing base lapse function point
  let normSq := gradientPairing base function function point
  let image := tensor *ᵥ raised
  let gradWeight := coordinateGradient base (weight base lapse function) point
  let ricci := ∑ first, ∑ second, raised first * raised second * coordinateRicci base point first second
  let lapseHessian := raised ⬝ᵥ (coordinateHessian base lapse point *ᵥ raised) -
    normSq * tensorTrace base (coordinateHessian base lapse) point
  let correction := image ⬝ᵥ ((base point)⁻¹ *ᵥ image) -
    (trace + pairing) * (raised ⬝ᵥ image) + trace * pairing * normSq
  have hweight : weightValue ≠ 0 := (weight_pos base lapse function hpositive).ne'
  have hsquare : weightValue ^ 2 = denominatorValue := Real.sq_sqrt (denominator_pos base lapse function hpositive).le
  have hgradient (output : SpatialIndex) :
      weightValue * gradWeight output = lapse point * (((base point)⁻¹ *ᵥ image) output - pairing * raised output) :=
    weight_mul_coordinateGradient base lapse function hpositive (hbase.of_le (by norm_num)) hsymmetric
      (hlapse.of_le (by norm_num)) (hfunction.of_le (by norm_num)) output
  have hleading : (∑ index, raised index *
      (lapse point * (∑ row, coordinateRicci base point row index * raised row) +
        coordinateLaplacian base lapse point * partialDerivative index function point -
        ∑ row, coordinateHessian base lapse point index row * raised row)) =
      lapse point * ricci - lapseHessian := by
    have hricci : (∑ index, raised index * ∑ row, coordinateRicci base point row index * raised row) = ricci := by
      dsimp only [ricci]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro row _
      apply Finset.sum_congr rfl
      intro index _
      ring
    have htrace : coordinateLaplacian base lapse point = tensorTrace base (coordinateHessian base lapse) point := rfl
    calc
      _ = lapse point * (∑ index, raised index * ∑ row, coordinateRicci base point row index * raised row) +
          coordinateLaplacian base lapse point * (∑ index, raised index * partialDerivative index function point) -
          ∑ index, raised index * ∑ row, coordinateHessian base lapse point index row * raised row := by
        calc
          _ = ∑ index, (
              lapse point * (raised index * ∑ row, coordinateRicci base point row index * raised row) +
                coordinateLaplacian base lapse point * (raised index * partialDerivative index function point) -
                raised index * ∑ row, coordinateHessian base lapse point index row * raised row) := by
            apply Finset.sum_congr rfl
            intro index _
            ring
          _ = _ := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by
        rw [hricci, htrace]
        dsimp only [lapseHessian, normSq, raised, gradientPairing]
        simp only [Matrix.mulVec, dotProduct]
        rw [show (∑ index, coordinateGradient base function point index * partialDerivative index function point) =
          ∑ index, partialDerivative index function point * coordinateGradient base function point index by
            apply Finset.sum_congr rfl
            intro index _
            ring]
        ring
  let rawWeight := fun index => partialDerivative index (weight base lapse function) point
  let covector := fun index => partialDerivative index function point
  have hbaseInverse : base point * (base point)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpositive.isUnit)
  have hbaseRaised : base point *ᵥ raised = covector := by
    change base point *ᵥ ((base point)⁻¹ *ᵥ covector) = covector
    rw [Matrix.mulVec_mulVec, hbaseInverse, Matrix.one_mulVec]
  have hbaseWeight : base point *ᵥ gradWeight = rawWeight := by
    change base point *ᵥ ((base point)⁻¹ *ᵥ rawWeight) = rawWeight
    rw [Matrix.mulVec_mulVec, hbaseInverse, Matrix.one_mulVec]
  have hbaseImage : base point *ᵥ ((base point)⁻¹ *ᵥ image) = image := by
    rw [Matrix.mulVec_mulVec, hbaseInverse, Matrix.one_mulVec]
  have hgradientVector : weightValue • gradWeight =
      lapse point • ((base point)⁻¹ *ᵥ image - pairing • raised) := by
    ext index
    exact hgradient index
  have hrawGradient : weightValue • rawWeight = lapse point • (image - pairing • covector) := by
    have h := congrArg (fun vector => base point *ᵥ vector) hgradientVector
    simpa only [Matrix.mulVec_smul, Matrix.mulVec_sub, hbaseWeight, hbaseImage, hbaseRaised] using h
  have hgradientTerm : weightValue *
      (∑ index, raised index *
        ((∑ row, ∑ column, (base point)⁻¹ row column * partialDerivative row (weight base lapse function) point *
          tensor column index) - partialDerivative index (weight base lapse function) point * trace)) =
      lapse point * correction := by
    have hinverse := hpositive.inv.isHermitian.isSymm
    have hcontraction : (∑ index, raised index *
        ((∑ row, ∑ column, (base point)⁻¹ row column * rawWeight row *
          tensor column index) - rawWeight index * trace)) =
        gradWeight ⬝ᵥ image - trace * (raised ⬝ᵥ rawWeight) := by
      have hfirst : (∑ index, ∑ row, ∑ column,
          raised index * ((base point)⁻¹ row column * rawWeight row * tensor column index)) =
          ∑ column, ∑ row, ∑ index,
            ((base point)⁻¹ column row * rawWeight row) * (tensor column index * raised index) := by
        calc
          _ = ∑ row, ∑ column, ∑ index,
              raised index * ((base point)⁻¹ row column * rawWeight row * tensor column index) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro row _
            rw [Finset.sum_comm]
          _ = _ := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro column _
            apply Finset.sum_congr rfl
            intro row _
            apply Finset.sum_congr rfl
            intro index _
            rw [hinverse.apply column row]
            ring
      have hsecond : (∑ index, raised index * (rawWeight index * trace)) =
          trace * (raised ⬝ᵥ rawWeight) := by
        simp only [dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro index _
        ring
      have hfirstPair : (∑ column, ∑ row, ∑ index,
          ((base point)⁻¹ column row * rawWeight row) * (tensor column index * raised index)) =
          gradWeight ⬝ᵥ image := by
        dsimp only [gradWeight, image]
        simp only [coordinateGradient, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro column _
        rw [Finset.sum_comm]
      calc
        _ = (∑ index, ∑ row, ∑ column,
            raised index * ((base point)⁻¹ row column * rawWeight row * tensor column index)) -
            ∑ index, raised index * (rawWeight index * trace) := by
          simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
        _ = _ := by rw [hfirst, hfirstPair, hsecond]
    rw [hcontraction]
    calc
      _ = (weightValue • gradWeight) ⬝ᵥ image - trace * (raised ⬝ᵥ (weightValue • rawWeight)) := by
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      _ = _ := by
        rw [hgradientVector, hrawGradient]
        simp only [smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub,
          smul_eq_mul]
        rw [dotProduct_comm ((base point)⁻¹ *ᵥ image) image,
          dotProduct_comm raised covector]
        change _ = lapse point *
          (image ⬝ᵥ ((base point)⁻¹ *ᵥ image) - (trace + pairing) * (raised ⬝ᵥ image) +
            trace * pairing * (covector ⬝ᵥ raised))
        ring
  have hdivide : (∑ index, raised index *
      ((∑ row, ∑ column, (base point)⁻¹ row column * rawWeight row * tensor column index) -
        rawWeight index * trace)) = lapse point / weightValue * correction := by
    apply (mul_left_cancel₀ hweight)
    rw [hgradientTerm]
    field_simp [hweight]
  have hsum : (∑ index, (lapse point / weightValue * raised index) *
      momentumDensity base (auxiliaryTensor base lapse function) point index) =
      -(lapse point / weightValue ^ 2) * (lapse point * ricci - lapseHessian) +
        (lapse point / weightValue ^ 3) * (lapse point / weightValue * correction) := by
    simp_rw [momentumDensity_auxiliaryTensor_ricci base lapse function hpositive hsymmetric hbase hlapse hfunction]
    calc
      _ = -(lapse point / weightValue ^ 2) *
          (∑ index, raised index *
            (lapse point * (∑ row, coordinateRicci base point row index * raised row) +
              coordinateLaplacian base lapse point * covector index -
              ∑ row, coordinateHessian base lapse point index row * raised row)) +
          (lapse point / weightValue ^ 3) *
            (∑ index, raised index *
              ((∑ row, ∑ column, (base point)⁻¹ row column * rawWeight row * tensor column index) -
                rawWeight index * trace)) := by
        calc
          _ = ∑ index, (
              -(lapse point / weightValue ^ 2) * (raised index *
                (lapse point * (∑ row, coordinateRicci base point row index * raised row) +
                  coordinateLaplacian base lapse point * covector index -
                  ∑ row, coordinateHessian base lapse point index row * raised row)) +
              (lapse point / weightValue ^ 3) * (raised index *
                ((∑ row, ∑ column, (base point)⁻¹ row column * rawWeight row * tensor column index) -
                  rawWeight index * trace))) := by
            apply Finset.sum_congr rfl
            intro index _
            change (lapse point / weightValue * raised index) *
                (-(lapse point * (∑ row, coordinateRicci base point row index * raised row) +
                    coordinateLaplacian base lapse point * covector index -
                    ∑ row, coordinateHessian base lapse point index row * raised row) / weightValue +
                  ((∑ row, ∑ column, (base point)⁻¹ row column * rawWeight row * tensor column index) -
                    rawWeight index * trace) / weightValue ^ 2) = _
            field_simp [hweight]
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [hleading, hdivide]
  change _ = -(lapse point ^ 2 / denominatorValue) * ricci +
    (lapse point / denominatorValue) * lapseHessian + (lapse point ^ 2 / denominatorValue ^ 2) * correction
  rw [hsum]
  calc
    _ = -(lapse point ^ 2 / weightValue ^ 2) * ricci +
        (lapse point / weightValue ^ 2) * lapseHessian + (lapse point ^ 2 / (weightValue ^ 2) ^ 2) * correction := by
      field_simp [hweight]
      ring
    _ = _ := by rw [hsquare]

theorem scalarCurvature_identity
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
        (tensorNormSq base (auxiliaryTensor base lapse function) point -
          tensorTrace base (auxiliaryTensor base lapse function) point ^ 2) +
        2 * ∑ index,
          (lapse point / weight base lapse function point * coordinateGradient base function point index) *
            momentumDensity base (auxiliaryTensor base lapse function) point index := by
  rw [scalarCurvature_gauss base lapse function hregion hpoint hpositive hsymmetric hbase hlapse hfunction,
    gaussForm_traceNorm_difference base lapse function (hpositive point hpoint) hsymmetric
      ((hfunction point hpoint).of_le (by norm_num)),
    auxiliary_square_difference base lapse function (hpositive point hpoint),
    momentum_pairing base lapse function (hpositive point hpoint) hsymmetric
      (hbase point hpoint) (hlapse point hpoint) (hfunction point hpoint)]
  ring

theorem weighted_scalarCurvature_identity
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {region : Set SpatialPoint}
    (hregion : IsOpen region) {point : SpatialPoint} (hpoint : point ∈ region)
    (hpositive : ∀ other ∈ region, (base other).PosDef)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row))
    (hbase : ∀ other ∈ region, ContDiffAt ℝ 2 base other)
    (hlapse : ∀ other ∈ region, ContDiffAt ℝ 2 lapse other)
    (hfunction : ∀ other ∈ region, ContDiffAt ℝ 3 function other) :
    lapseWeight base lapse function point * coordinateScalarCurvature (metric base lapse function) point =
      lapseWeight base lapse function point *
        (coordinateScalarCurvature base point + tensorNormSq base (auxiliaryTensor base lapse function) point -
          tensorTrace base (auxiliaryTensor base lapse function) point ^ 2) +
        2 * covectorDivergence base
          (tensorVectorCovector (traceReverse base (auxiliaryTensor base lapse function))
            (shiftVector base lapse function)) point := by
  have hp := hpositive point hpoint
  have hweight := (weight_pos base lapse function hp).ne'
  have hpair : (∑ index, momentumDensity base (auxiliaryTensor base lapse function) point index *
      shiftVector base lapse function point index) =
      lapseWeight base lapse function point *
        ∑ index, (lapse point / weight base lapse function point * coordinateGradient base function point index) *
          momentumDensity base (auxiliaryTensor base lapse function) point index := by
    simp only [shiftVector, Pi.smul_apply, smul_eq_mul, lapseWeight, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro index _
    field_simp [hweight]
  rw [scalarCurvature_identity base lapse function hregion hpoint hpositive hsymmetric hbase hlapse hfunction,
    covectorDivergence_traceReverse_shift base lapse function hp hsymmetric
      (hbase point hpoint) (hlapse point hpoint) (hfunction point hpoint), hpair]
  ring

end

end JSPPenrose.WarpedGraph
