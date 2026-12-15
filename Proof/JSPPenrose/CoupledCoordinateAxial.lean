module

public import JSPPenrose.CoupledCoordinateDivergence
public import JSPPenrose.CoupledDenominatorGrowth
public import JSPPenrose.AxialSchurFactor

/-!
The coordinate coupled principal has the axial rank modification in the
actual inverse metric. Profile bounds use the corresponding metric norm.
-/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

private theorem coordinateFluxWeight_sq (base : TensorField) (lapse : ℝ → ℝ)
    (height function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) :
    coordinateFluxWeight base lapse height function point ^ 2 =
      lapse (height point) ^ 2 /
        (1 + lapse (height point) ^ 2 * WarpedGraph.gradientPairing base function function point) := by
  have hnorm := coordinateSquaredSlope_nonneg base function hpositive
  unfold coordinateFluxWeight normSquareFluxWeight
  rw [div_pow, Real.sq_sqrt (by positivity)]

theorem coordinatePrincipal_correction (base : TensorField) (lapse : ℝ → ℝ)
    (height function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) (hlapsePositive : ∀ time, 0 < lapse time)
    (hmonotone : Monotone lapse) :
    (((logarithmicSlope lapse (height point) + 4) /
      normSquareResponse lapse (height point) (WarpedGraph.gradientPairing base function function point)) *
        coordinateFluxWeight base lapse height function point ^ 2) *
          WarpedGraph.gradientPairing base function function point =
      1 - coordinateAxialCoefficient base lapse height function point := by
  have hnorm := coordinateSquaredSlope_nonneg base function hpositive
  have hdenominator : 0 < 1 + lapse (height point) ^ 2 *
      WarpedGraph.gradientPairing base function function point := by positivity
  have hresponse := (normSquareResponse_pos lapse hlapsePositive hmonotone
    (height point) (WarpedGraph.gradientPairing base function function point) hnorm).ne'
  rw [coordinateFluxWeight_sq base lapse height function hpositive]
  let w := lapse (height point)
  let s := WarpedGraph.gradientPairing base function function point
  let p := logarithmicSlope lapse (height point)
  let D := 1+w^2*s
  let R := 4+p*(1-D⁻¹)
  have hD : D ≠ 0 := hdenominator.ne'
  have hR : R ≠ 0 := hresponse
  have rel : D*R = 4+(p+4)*w^2*s := by
    dsimp only [R]
    calc
      D*(4+p*(1-D⁻¹)) = 4*D+p*(D-D*D⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hD]; dsimp only [D]; ring
  change ((p+4)/R*(w^2/D))*s = 1-4/(D*R)
  calc
    _ = ((p+4)*w^2*s)/(D*R) := by ring
    _ = (D*R-4)/(D*R) := by congr 1; linarith only [rel]
    _ = _ := by field_simp [hD,hR]

theorem coordinatePrincipal_eq_axial_modification (base : TensorField) (lapse : ℝ → ℝ)
    (height function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) (hlapsePositive : ∀ time, 0 < lapse time)
    (hmonotone : Monotone lapse)
    (hnonzero : WarpedGraph.gradientPairing base function function point ≠ 0) :
    coordinateCoupledPrincipal base lapse height function point =
      (base point)⁻¹ -
        ((1 - coordinateAxialCoefficient base lapse height function point) /
          WarpedGraph.gradientPairing base function function point) •
            Matrix.vecMulVec (coordinateGradient base function point) (coordinateGradient base function point) := by
  have hcoefficient := coordinatePrincipal_correction base lapse height function hpositive hlapsePositive hmonotone
  have hfactor : (logarithmicSlope lapse (height point) + 4) /
      normSquareResponse lapse (height point) (WarpedGraph.gradientPairing base function function point) *
        coordinateFluxWeight base lapse height function point ^ 2 =
      (1 - coordinateAxialCoefficient base lapse height function point) /
        WarpedGraph.gradientPairing base function function point :=
    (eq_div_iff hnonzero).mpr hcoefficient
  unfold coordinateCoupledPrincipal
  rw [hfactor]

theorem coordinateSquaredSlope_eq_zero_iff (base : TensorField) (function : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpositive : (base point).PosDef) :
    WarpedGraph.gradientPairing base function function point = 0 ↔
      (fun index => partialDerivative index function point) = 0 := by
  constructor
  · intro hzero
    by_contra hnonzero
    have hstrict := hpositive.inv.dotProduct_mulVec_pos hnonzero
    have hnorm : 0 < WarpedGraph.gradientPairing base function function point := by
      simpa only [WarpedGraph.gradientPairing, coordinateGradient, dotProduct, Matrix.mulVec,
        star_trivial] using hstrict
    exact (ne_of_gt hnorm) hzero
  · intro hzero
    simp only [WarpedGraph.gradientPairing, coordinateGradient, show ∀ index,
      partialDerivative index function point = 0 from congrFun hzero, mul_zero,
      zero_mul, Finset.sum_const_zero]

theorem coordinatePrincipal_eq_inverse_of_zero_slope (base : TensorField) (lapse : ℝ → ℝ)
    (height function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hzero : WarpedGraph.gradientPairing base function function point = 0) :
    coordinateCoupledPrincipal base lapse height function point = (base point)⁻¹ := by
  have hpartial := (coordinateSquaredSlope_eq_zero_iff base function hpositive).mp hzero
  have hgradient : coordinateGradient base function point = 0 := by
    funext index
    simp only [coordinateGradient, show ∀ other, partialDerivative other function point = 0 from congrFun hpartial,
      mul_zero, Finset.sum_const_zero, Pi.zero_apply]
  have houter : Matrix.vecMulVec (0 : CartesianPoint) (0 : CartesianPoint) = 0 := by
    ext row column
    simp only [Matrix.vecMulVec_apply, Pi.zero_apply, zero_mul, Matrix.zero_apply]
  simp only [coordinateCoupledPrincipal, hgradient, houter, smul_zero, sub_zero]

theorem coordinateAxialCoefficient_eq_one_of_zero_slope (base : TensorField) (lapse : ℝ → ℝ)
    (height function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hzero : WarpedGraph.gradientPairing base function function point = 0) :
    coordinateAxialCoefficient base lapse height function point = 1 := by
  simp only [coordinateAxialCoefficient, hzero, mul_zero, add_zero,
    normSquareResponse, inv_one, sub_self, zero_add, one_mul]
  norm_num

theorem coordinatePrincipal_eq_schur_of_aligned_slope (base : TensorField) (lapse : ℝ → ℝ)
    (height function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) (hlapsePositive : ∀ time, 0 < lapse time)
    (hmonotone : Monotone lapse) (amplitude : ℝ) (hamplitude : amplitude ≠ 0)
    (haligned : (fun index => partialDerivative index function point) =
      amplitude • (Pi.single (0 : SpatialIndex) (1 : ℝ))) :
    coordinateCoupledPrincipal base lapse height function point =
      AxialSchur.modifiedMatrix ((base point)⁻¹) (coordinateAxialCoefficient base lapse height function point) := by
  have hgradient : coordinateGradient base function point = amplitude • ((base point)⁻¹).col 0 := by
    change (base point)⁻¹ *ᵥ (fun index => partialDerivative index function point) = _
    rw [haligned, Matrix.mulVec_smul, Matrix.mulVec_single_one]
  have hnorm : WarpedGraph.gradientPairing base function function point =
      amplitude ^ 2 * (base point)⁻¹ 0 0 := by
    change (fun index => partialDerivative index function point) ⬝ᵥ coordinateGradient base function point = _
    rw [haligned, hgradient]
    simp only [smul_dotProduct, dotProduct_smul, single_one_dotProduct, Matrix.col_apply, smul_eq_mul]
    ring
  have hentry : (base point)⁻¹ 0 0 ≠ 0 := hpositive.inv.diag_pos.ne'
  have hnormNonzero : WarpedGraph.gradientPairing base function function point ≠ 0 := by
    rw [hnorm]
    exact mul_ne_zero (pow_ne_zero _ hamplitude) hentry
  rw [coordinatePrincipal_eq_axial_modification base lapse height function hpositive hlapsePositive hmonotone hnormNonzero]
  rw [hgradient, hnorm]
  unfold AxialSchur.modifiedMatrix
  apply congrArg (fun correction : CovariantTensor => (base point)⁻¹ - correction)
  ext row column
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
  field_simp [hamplitude, hentry]
  <;> ring

private theorem norm_real_sqrt (value : ℝ) (hnonnegative : 0 ≤ value) :
    ‖Real.sqrt value‖ ^ 2 = value := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hnonnegative]

theorem coordinateProfileHeight_eq (base : TensorField) (function : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpositive : (base point).PosDef)
    (scale : ℝ) (hscale : 0 < scale) (height prescribed : ℝ)
    (hequation : heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing base function function point) height = prescribed) :
    height = profileHeight scale hscale
      (prescribed, Real.sqrt (WarpedGraph.gradientPairing base function function point)) := by
  apply profileHeight_unique scale hscale
    (prescribed, Real.sqrt (WarpedGraph.gradientPairing base function function point))
  rw [norm_real_sqrt _ (coordinateSquaredSlope_nonneg base function hpositive)]
  exact hequation

theorem coordinateProfile_axial_lower_bound (base : TensorField)
    (height prescribed function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) {scale bound : ℝ} (hscale : 4 ≤ scale)
    (hbound : 0 ≤ bound) (hprescribed : prescribed point ≤ bound)
    (hequation : heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing base function function point) (height point) = prescribed point) :
    (4 / ((4 + scale) * (1 + Real.exp (8 * bound)))) /
        (1 + Real.sqrt (WarpedGraph.gradientPairing base function function point)) ≤
      coordinateAxialCoefficient base (profileLapse scale) height function point := by
  have hnorm := coordinateSquaredSlope_nonneg base function hpositive
  have hheight := coordinateProfileHeight_eq base function hpositive scale (by linarith)
    (height point) (prescribed point) hequation
  have hboundActual := profileHeight_axial_lower_bound hscale hbound
    (prescribed point, Real.sqrt (WarpedGraph.gradientPairing base function function point)) hprescribed
  rw [← hheight] at hboundActual
  simpa only [axialCoefficient, heightDenominator, heightResponse, heightFraction,
    coordinateAxialCoefficient, normSquareResponse, norm_real_sqrt _ hnorm, Real.sq_sqrt hnorm,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using hboundActual

end

end JSPPenrose.CoupledWarp
