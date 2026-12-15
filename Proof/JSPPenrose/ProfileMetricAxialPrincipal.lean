import JSPPenrose.MetricAxialPrincipal
import JSPPenrose.CoupledSpatialFluxSmooth

/-! The actual smooth profile principal matrix has the metric axial formula, including zero covectors. -/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter Matrix Set
open scoped BigOperators ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise

def rawCoordinateAxialCoefficient (scale : ℝ) (hscale : 0 < scale)
    (matrix : CovariantTensor) (prescribed : ℝ) (covector : SpatialPoint) : ℝ :=
  normSquareAxialCoefficient (profileLapse scale)
    (rawCoordinateHeight scale hscale matrix prescribed covector)
    (inner ℝ covector (Elliptic.matrixCLM matrix covector))

theorem rawCoordinateAxialCoefficient_zero (scale : ℝ) (hscale : 0 < scale)
    (matrix : CovariantTensor) (prescribed : ℝ) :
    rawCoordinateAxialCoefficient scale hscale matrix prescribed 0 = 1 := by
  simp only [rawCoordinateAxialCoefficient, inner_zero_left, normSquareAxialCoefficient_zero]

theorem rawCoordinateAxialCoefficient_bounds (scale : ℝ) (hscale : 0 < scale)
    (matrix : CovariantTensor) (hpositive : matrix.PosDef) (prescribed : ℝ) (covector : SpatialPoint) :
    0 < rawCoordinateAxialCoefficient scale hscale matrix prescribed covector ∧
      rawCoordinateAxialCoefficient scale hscale matrix prescribed covector ≤ 1 := by
  have hnorm : 0 ≤ inner ℝ covector (Elliptic.matrixCLM matrix covector) := by
    rw [← positiveMatrixFrame_norm_sq matrix hpositive.posSemidef]
    positivity
  have h := normSquareViscousAxialCoefficient_bounds (profileLapse scale) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le)
    (rawCoordinateHeight scale hscale matrix prescribed covector)
    (inner ℝ covector (Elliptic.matrixCLM matrix covector)) 0 hnorm (by norm_num)
  rw [normSquareViscousAxialCoefficient_zero_viscosity (profileLapse scale)
    (profileLapse_pos scale) _ _ hnorm] at h
  have hdenominator : 0 < 1 + profileLapse scale
      (rawCoordinateHeight scale hscale matrix prescribed covector) ^ 2 *
      inner ℝ covector (Elliptic.matrixCLM matrix covector) := by positivity
  exact ⟨div_pos (by norm_num) (mul_pos hdenominator
    (normSquareResponse_pos (profileLapse scale) (profileLapse_pos scale)
      (profileLapse_monotone hscale.le) _ _ hnorm)), h.2⟩

private theorem normSquare_principal_correction
    (lapse : ℝ → ℝ) (height normSq : ℝ)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse) (hnorm : 0 ≤ normSq) :
    (((logarithmicSlope lapse height + 4) / normSquareResponse lapse height normSq) *
      normSquareFluxWeight lapse height normSq ^ 2) * normSq =
        1 - normSquareAxialCoefficient lapse height normSq := by
  have hdenominator : 0 < 1 + lapse height ^ 2 * normSq := by positivity
  have hresponse := (normSquareResponse_pos lapse hpositive hmonotone height normSq hnorm).ne'
  have hweight : normSquareFluxWeight lapse height normSq ^ 2 =
      lapse height ^ 2 / (1 + lapse height ^ 2 * normSq) := by
    rw [normSquareFluxWeight, div_pow, Real.sq_sqrt hdenominator.le]
  rw [hweight]
  unfold normSquareAxialCoefficient normSquareResponse at *
  let d := 1 + lapse height ^ 2 * normSq
  have hd : d ≠ 0 := hdenominator.ne'
  let R := 4 + logarithmicSlope lapse height * (1 - d⁻¹)
  have hR : R ≠ 0 := hresponse
  change ((logarithmicSlope lapse height + 4) / R * (lapse height ^ 2 / d)) * normSq = 1 - 4 / (d * R)
  apply mul_right_cancel₀ (mul_ne_zero hd hR)
  field_simp
  dsimp only [R]
  field_simp
  dsimp only [d]
  ring

theorem rawCoordinatePrincipal_correction
    (scale : ℝ) (hscale : 0 < scale) (matrix : CovariantTensor) (hpositive : matrix.PosDef)
    (prescribed : ℝ) (covector : SpatialPoint) :
    (((logarithmicSlope (profileLapse scale) (rawCoordinateHeight scale hscale matrix prescribed covector) + 4) /
      normSquareResponse (profileLapse scale) (rawCoordinateHeight scale hscale matrix prescribed covector)
        (inner ℝ covector (Elliptic.matrixCLM matrix covector))) *
      rawCoordinateFluxWeight scale hscale matrix prescribed covector ^ 2) *
        inner ℝ covector (Elliptic.matrixCLM matrix covector) =
      1 - rawCoordinateAxialCoefficient scale hscale matrix prescribed covector := by
  have hnorm : 0 ≤ inner ℝ covector (Elliptic.matrixCLM matrix covector) := by
    rw [← positiveMatrixFrame_norm_sq matrix hpositive.posSemidef]
    positivity
  exact normSquare_principal_correction (profileLapse scale)
    (rawCoordinateHeight scale hscale matrix prescribed covector)
    (inner ℝ covector (Elliptic.matrixCLM matrix covector)) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le) hnorm

theorem rawCoordinatePrincipal_eq_metricAxialPrincipal
    (scale : ℝ) (hscale : 0 < scale) (matrix : CovariantTensor) (hpositive : matrix.PosDef)
    (prescribed : ℝ) (covector : SpatialPoint) :
    rawCoordinatePrincipal scale hscale matrix prescribed covector =
      metricAxialPrincipal matrix (rawCoordinateAxialCoefficient scale hscale matrix prescribed covector) covector := by
  by_cases hzero : covector = 0
  · subst covector
    ext row column
    simp only [rawCoordinatePrincipal, metricAxialPrincipal_zero, map_zero, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, sub_zero,
      smul_eq_mul]
  · have hnorm : 0 < inner ℝ covector (Elliptic.matrixCLM matrix covector) := by
      have hnonzero : WithLp.ofLp covector ≠ 0 := by
        intro hequal
        exact hzero (PiLp.ext fun index => congrFun hequal index)
      rw [Elliptic.matrixCLM, Matrix.inner_toEuclideanCLM]
      simpa only [star_trivial] using hpositive.dotProduct_mulVec_pos hnonzero
    have hfactor := rawCoordinatePrincipal_correction scale hscale matrix hpositive prescribed covector
    have hcoefficient : ((logarithmicSlope (profileLapse scale)
          (rawCoordinateHeight scale hscale matrix prescribed covector) + 4) /
        normSquareResponse (profileLapse scale)
          (rawCoordinateHeight scale hscale matrix prescribed covector)
          (inner ℝ covector (Elliptic.matrixCLM matrix covector))) *
        rawCoordinateFluxWeight scale hscale matrix prescribed covector ^ 2 =
      (1 - rawCoordinateAxialCoefficient scale hscale matrix prescribed covector) /
        inner ℝ (Elliptic.matrixCLM matrix covector) covector := by
      rw [show inner ℝ (Elliptic.matrixCLM matrix covector) covector =
        inner ℝ covector (Elliptic.matrixCLM matrix covector) from real_inner_comm _ _]
      exact (eq_div_iff hnorm.ne').mpr hfactor
    ext row column
    change matrix row column -
      (((logarithmicSlope (profileLapse scale) (rawCoordinateHeight scale hscale matrix prescribed covector) + 4) /
        normSquareResponse (profileLapse scale) (rawCoordinateHeight scale hscale matrix prescribed covector)
          (inner ℝ covector (Elliptic.matrixCLM matrix covector))) *
          rawCoordinateFluxWeight scale hscale matrix prescribed covector ^ 2) *
            (Elliptic.matrixCLM matrix covector row * Elliptic.matrixCLM matrix covector column) = _
    simp only [hcoefficient, metricAxialPrincipal, Matrix.sub_apply, Matrix.smul_apply,
      axialProjection, smul_eq_mul]

theorem rawCoordinateHeight_contDiffAt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (scale : ℝ) (hscale : 0 < scale)
    (matrix : X → CovariantTensor) (prescribed : X → ℝ) (covector : X → SpatialPoint)
    {point : X} (hmatrix : ContDiffAt ℝ ∞ matrix point)
    (hprescribed : ContDiffAt ℝ ∞ prescribed point) (hcovector : ContDiffAt ℝ ∞ covector point)
    (hnonnegative : ∀ᶠ other in 𝓝 point,
      0 ≤ inner ℝ (covector other) (Elliptic.matrixCLM (matrix other) (covector other))) :
    ContDiffAt ℝ ∞ (fun other =>
      rawCoordinateHeight scale hscale (matrix other) (prescribed other) (covector other)) point := by
  have haction : ContDiffAt ℝ ∞
      (fun other => Elliptic.matrixCLM (matrix other) (covector other)) point :=
    (RegularizedNorm.matrixOperatorMap.contDiff.contDiffAt.comp point hmatrix).clm_apply hcovector
  have hnorm : ContDiffAt ℝ ∞ (fun other =>
      inner ℝ (covector other) (Elliptic.matrixCLM (matrix other) (covector other))) point :=
    hcovector.inner ℝ haction
  have hequation : ∀ᶠ other in 𝓝 point,
      heightResidual (profileLapse scale)
        (inner ℝ (covector other) (Elliptic.matrixCLM (matrix other) (covector other)))
        (rawCoordinateHeight scale hscale (matrix other) (prescribed other) (covector other)) =
          prescribed other := by
    filter_upwards [hnonnegative] with other hother
    have h := profileHeight_equation scale hscale
      (prescribed other, Real.sqrt (inner ℝ (covector other)
        (Elliptic.matrixCLM (matrix other) (covector other))))
    simpa only [rawCoordinateHeight, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hother] using h
  exact contDiffAt_height_of_normSquare_equation (profileLapse scale)
    (profileLapse_contDiff scale) (profileLapse_pos scale) (profileLapse_monotone hscale.le)
    (fun other => rawCoordinateHeight scale hscale (matrix other) (prescribed other) (covector other))
    prescribed (fun other => inner ℝ (covector other) (Elliptic.matrixCLM (matrix other) (covector other)))
    hprescribed hnorm hnonnegative hequation

theorem rawCoordinateAxialCoefficient_contDiffAt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (scale : ℝ) (hscale : 0 < scale)
    (matrix : X → CovariantTensor) (prescribed : X → ℝ) (covector : X → SpatialPoint)
    {point : X} (hmatrix : ContDiffAt ℝ ∞ matrix point)
    (hprescribed : ContDiffAt ℝ ∞ prescribed point) (hcovector : ContDiffAt ℝ ∞ covector point)
    (hnonnegative : ∀ᶠ other in 𝓝 point,
      0 ≤ inner ℝ (covector other) (Elliptic.matrixCLM (matrix other) (covector other))) :
    ContDiffAt ℝ ∞ (fun other =>
      rawCoordinateAxialCoefficient scale hscale (matrix other) (prescribed other) (covector other)) point := by
  let height := fun other => rawCoordinateHeight scale hscale (matrix other) (prescribed other) (covector other)
  let normSq := fun other => inner ℝ (covector other) (Elliptic.matrixCLM (matrix other) (covector other))
  have hheight := rawCoordinateHeight_contDiffAt scale hscale matrix prescribed covector
    hmatrix hprescribed hcovector hnonnegative
  have hraised : ContDiffAt ℝ ∞
      (fun other => Elliptic.matrixCLM (matrix other) (covector other)) point :=
    (RegularizedNorm.matrixOperatorMap.contDiff.contDiffAt.comp point hmatrix).clm_apply hcovector
  have hnorm : ContDiffAt ℝ ∞ normSq point := hcovector.inner ℝ hraised
  have hlapse : ContDiffAt ℝ ∞ (fun other => profileLapse scale (height other)) point :=
    (profileLapse_contDiff scale).contDiffAt.comp point hheight
  have hslope : ContDiffAt ℝ ∞ (fun other => logarithmicSlope (profileLapse scale) (height other)) point := by
    simpa only [logarithmicSlope_profileLapse] using!
      (profileSlope_contDiff scale).contDiffAt.comp point hheight
  have hdenominator : ContDiffAt ℝ ∞ (fun other => 1 + profileLapse scale (height other) ^ 2 * normSq other) point :=
    contDiffAt_const.add ((hlapse.pow 2).mul hnorm)
  have hdenominatorPositive : 0 < 1 + profileLapse scale (height point) ^ 2 * normSq point := by
    have hnormPoint : 0 ≤ normSq point := hnonnegative.self_of_nhds
    positivity
  have hresponse : ContDiffAt ℝ ∞ (fun other =>
      normSquareResponse (profileLapse scale) (height other) (normSq other)) point := by
    simpa only [normSquareResponse] using!
      contDiffAt_const.add (hslope.mul (contDiffAt_const.sub (hdenominator.inv hdenominatorPositive.ne')))
  have hresponsePositive : 0 < normSquareResponse (profileLapse scale) (height point) (normSq point) :=
    normSquareResponse_pos (profileLapse scale) (profileLapse_pos scale) (profileLapse_monotone hscale.le)
      (height point) (normSq point) hnonnegative.self_of_nhds
  simpa only [rawCoordinateAxialCoefficient, normSquareAxialCoefficient, height, normSq] using!
    contDiffAt_const.div (hdenominator.mul hresponse) (mul_pos hdenominatorPositive hresponsePositive).ne'

theorem rawCoordinatePrincipal_contDiffAt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (scale : ℝ) (hscale : 0 < scale)
    (matrix : X → CovariantTensor) (prescribed : X → ℝ) (covector : X → SpatialPoint)
    {point : X} (hmatrix : ContDiffAt ℝ ∞ matrix point)
    (hprescribed : ContDiffAt ℝ ∞ prescribed point) (hcovector : ContDiffAt ℝ ∞ covector point)
    (hnonnegative : ∀ᶠ other in 𝓝 point,
      0 ≤ inner ℝ (covector other) (Elliptic.matrixCLM (matrix other) (covector other))) :
    ContDiffAt ℝ ∞ (fun other =>
      rawCoordinatePrincipal scale hscale (matrix other) (prescribed other) (covector other)) point := by
  have hheight := rawCoordinateHeight_contDiffAt scale hscale matrix prescribed covector
    hmatrix hprescribed hcovector hnonnegative
  have hweight := rawCoordinateFluxWeight_contDiffAt scale hscale matrix prescribed covector
    hmatrix hprescribed hcovector hnonnegative
  let height := fun other => rawCoordinateHeight scale hscale (matrix other) (prescribed other) (covector other)
  let normSq := fun other => inner ℝ (covector other) (Elliptic.matrixCLM (matrix other) (covector other))
  have hraised : ContDiffAt ℝ ∞
      (fun other => Elliptic.matrixCLM (matrix other) (covector other)) point :=
    (RegularizedNorm.matrixOperatorMap.contDiff.contDiffAt.comp point hmatrix).clm_apply hcovector
  have hnorm : ContDiffAt ℝ ∞ normSq point := hcovector.inner ℝ hraised
  have hlapse : ContDiffAt ℝ ∞ (fun other => profileLapse scale (height other)) point :=
    (profileLapse_contDiff scale).contDiffAt.comp point hheight
  have hslope : ContDiffAt ℝ ∞ (fun other => logarithmicSlope (profileLapse scale) (height other)) point := by
    simpa only [logarithmicSlope_profileLapse] using!
      (profileSlope_contDiff scale).contDiffAt.comp point hheight
  have hdenominator : ContDiffAt ℝ ∞ (fun other => 1 + profileLapse scale (height other) ^ 2 * normSq other) point :=
    contDiffAt_const.add ((hlapse.pow 2).mul hnorm)
  have hdenominatorPositive : 0 < 1 + profileLapse scale (height point) ^ 2 * normSq point := by
    have hnonnegativePoint := hnonnegative.self_of_nhds
    change 0 ≤ normSq point at hnonnegativePoint
    positivity
  have hresponse : ContDiffAt ℝ ∞ (fun other =>
      normSquareResponse (profileLapse scale) (height other) (normSq other)) point := by
    simpa only [normSquareResponse] using!
      contDiffAt_const.add (hslope.mul (contDiffAt_const.sub (hdenominator.inv hdenominatorPositive.ne')))
  have hresponsePositive : 0 < normSquareResponse (profileLapse scale) (height point) (normSq point) :=
    normSquareResponse_pos (profileLapse scale) (profileLapse_pos scale) (profileLapse_monotone hscale.le)
      (height point) (normSq point) hnonnegative.self_of_nhds
  have hfactor : ContDiffAt ℝ ∞ (fun other =>
      ((logarithmicSlope (profileLapse scale) (height other) + 4) /
        normSquareResponse (profileLapse scale) (height other) (normSq other)) *
          rawCoordinateFluxWeight scale hscale (matrix other) (prescribed other) (covector other) ^ 2) point :=
    ((hslope.add contDiffAt_const).div hresponse hresponsePositive.ne').mul (hweight.pow 2)
  apply contDiffAt_pi.mpr
  intro row
  apply contDiffAt_pi.mpr
  intro column
  have hentry := (tensorEntryMap row column).contDiff.contDiffAt.comp point hmatrix
  have hrow := (contDiffAt_piLp 2).mp hraised row
  have hcolumn := (contDiffAt_piLp 2).mp hraised column
  simpa only [rawCoordinatePrincipal, height, normSq, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul] using! hentry.sub (hfactor.mul (hrow.mul hcolumn))

end

end JSPPenrose.CoupledWarp
