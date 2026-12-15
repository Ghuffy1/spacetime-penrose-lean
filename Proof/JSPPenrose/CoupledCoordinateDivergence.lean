module

public import JSPPenrose.CoupledNormSquareDerivative
public import JSPPenrose.WarpedGraphGradientProduct

/-!
The spatial divergence of the actual frozen-value flux, using the varying
coordinate metric and the height determined by its implicit equation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

def coordinateFluxWeight (base : TensorField) (lapse : ℝ → ℝ)
    (height function : SpatialPoint → ℝ) (point : SpatialPoint) : ℝ :=
  normSquareFluxWeight lapse (height point) (WarpedGraph.gradientPairing base function function point)

def coordinateAxialCoefficient (base : TensorField) (lapse : ℝ → ℝ)
    (height function : SpatialPoint → ℝ) (point : SpatialPoint) : ℝ :=
  4 / ((1 + lapse (height point) ^ 2 * WarpedGraph.gradientPairing base function function point) *
    normSquareResponse lapse (height point) (WarpedGraph.gradientPairing base function function point))

def coordinateCoupledPrincipal (base : TensorField) (lapse : ℝ → ℝ)
    (height function : SpatialPoint → ℝ) : TensorField := fun point =>
  (base point)⁻¹ -
    (((logarithmicSlope lapse (height point) + 4) /
      normSquareResponse lapse (height point) (WarpedGraph.gradientPairing base function function point)) *
        coordinateFluxWeight base lapse height function point ^ 2) •
          Matrix.vecMulVec (coordinateGradient base function point) (coordinateGradient base function point)

def coordinateScalarFlux (base : TensorField) (lapse : ℝ → ℝ)
    (height function : SpatialPoint → ℝ) : SpatialPoint → CartesianPoint := fun point =>
  coordinateFluxWeight base lapse height function point • coordinateGradient base function point

private theorem gradient_covariantDerivative (base : TensorField) (function : SpatialPoint → ℝ)
    {point : SpatialPoint} (hbase : ContDiffAt ℝ 1 base point) (hpositive : (base point).PosDef)
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first))
    (hfunction : ContDiffAt ℝ 2 function point) (direction output : SpatialIndex) :
    WarpedGraph.vectorDerivative base (coordinateGradient base function) point direction output =
      ∑ index, (base point)⁻¹ output index * coordinateHessian base function point direction index := by
  have h := WarpedGraph.raised_shift_derivative base (fun _ => (1 : ℝ)) function hbase hpositive
    hsymmetric contDiffAt_const hfunction direction output
  have unitShift : WarpedGraph.shiftVector base (fun _ => (1 : ℝ)) function = coordinateGradient base function := by
    funext p
    simp only [WarpedGraph.shiftVector,one_pow,one_smul]
  simpa only [unitShift, Pi.one_apply, one_pow, one_smul,
    WarpedGraph.shiftCovector, one_mul, WarpedGraph.covectorDerivative, coordinateHessian] using h

private theorem covectorDivergence_loweredVector (base : TensorField)
    (vector : SpatialPoint → CartesianPoint) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first))
    (hbase : ∀ first second, DifferentiableAt ℝ (fun other => base other first second) point)
    (hvector : ∀ output, DifferentiableAt ℝ (fun other => vector other output) point) :
    WarpedGraph.covectorDivergence base (WarpedGraph.tensorVectorCovector base vector) point =
      ∑ index, WarpedGraph.vectorDerivative base vector point index index := by
  unfold WarpedGraph.covectorDivergence
  simp_rw [WarpedGraph.covectorDerivative_loweredVector base vector hpositive hsymmetric hbase hvector]
  simp only [Finset.mul_sum]
  calc
    _ = ∑ first, ∑ output, (∑ second, (base point)⁻¹ first second * base point second output) *
        WarpedGraph.vectorDerivative base vector point first output := by
      apply Finset.sum_congr rfl
      intro first _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro output _
      simp only [Finset.sum_mul, mul_assoc]
    _ = _ := by
      have hinverse := Matrix.nonsing_inv_mul (base point) (isUnit_iff_ne_zero.mpr hpositive.det_pos.ne')
      have hinverseEntry (first output : SpatialIndex) :
          (∑ second, (base point)⁻¹ first second * base point second output) =
            (1 : CovariantTensor) first output := by
        exact congrArg (fun matrix : CovariantTensor => matrix first output) hinverse
      simp_rw [hinverseEntry]
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem coordinateSquaredSlope_nonneg (base : TensorField) (function : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpositive : (base point).PosDef) :
    0 ≤ WarpedGraph.gradientPairing base function function point := by
  change 0 ≤ (fun index => partialDerivative index function point) ⬝ᵥ
    ((base point)⁻¹ *ᵥ (fun index => partialDerivative index function point))
  simpa only [star_trivial] using
    hpositive.inv.posSemidef.dotProduct_mulVec_nonneg (fun index => partialDerivative index function point)

private theorem coordinateSquaredSlope_differentiable (base : TensorField)
    (function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ 1 base point) (hpositive : (base point).PosDef)
    (hfunction : ContDiffAt ℝ 2 function point) :
    DifferentiableAt ℝ (WarpedGraph.gradientPairing base function function) point := by
  have hgradient := contDiffAt_coordinateGradient_order 1 hbase hfunction hpositive.det_pos.ne'
  unfold WarpedGraph.gradientPairing
  apply DifferentiableAt.fun_sum
  intro index _
  exact (((hfunction.fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiffAt_const (c := spatialDirection index))).differentiableAt one_ne_zero).mul
      ((contDiffAt_pi.mp hgradient index).differentiableAt one_ne_zero)

theorem partialDerivative_coordinateSquaredSlope (base : TensorField)
    (function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ 1 base point) (hpositive : (base point).PosDef)
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first))
    (hfunction : ContDiffAt ℝ 2 function point) (direction : SpatialIndex) :
    partialDerivative direction (WarpedGraph.gradientPairing base function function) point =
      2 * ∑ index, coordinateHessian base function point direction index *
        coordinateGradient base function point index := by
  have hpartial (index : SpatialIndex) : DifferentiableAt ℝ (partialDerivative index function) point :=
    ((hfunction.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := spatialDirection index))).differentiableAt one_ne_zero
  have hgradient := contDiffAt_coordinateGradient_order 1 hbase hfunction hpositive.det_pos.ne'
  have hcomponent (index : SpatialIndex) :=
    (contDiffAt_pi.mp hgradient index).differentiableAt one_ne_zero
  unfold WarpedGraph.gradientPairing
  rw [partialDerivative_sum
    (f := fun (index : SpatialIndex) (other : SpatialPoint) =>
      partialDerivative index function other * coordinateGradient base function other index)
    Finset.univ (fun index _ => by
      exact (hpartial index).fun_mul (hcomponent index)) direction]
  simp_rw [partialDerivative_mul (hpartial _) (hcomponent _)]
  have hfirstD (index : SpatialIndex) :
      partialDerivative direction (partialDerivative index function) point =
        coordinateHessian base function point direction index +
          ∑ output, coordinateChristoffel base point output direction index * partialDerivative output function point := by
    unfold coordinateHessian
    ring
  have hsecondD (index : SpatialIndex) :
      partialDerivative direction (fun other => coordinateGradient base function other index) point =
        (∑ output, (base point)⁻¹ index output * coordinateHessian base function point direction output) -
          ∑ output, coordinateChristoffel base point index direction output * coordinateGradient base function point output := by
    have h := gradient_covariantDerivative base function hbase hpositive hsymmetric hfunction direction index
    unfold WarpedGraph.vectorDerivative at h
    linarith only [h]
  simp_rw [hfirstD, hsecondD]
  have hcancel :
      (∑ index, ∑ output, coordinateChristoffel base point output direction index *
        partialDerivative output function point * coordinateGradient base function point index) =
      ∑ index, ∑ output, partialDerivative index function point *
        (coordinateChristoffel base point index direction output * coordinateGradient base function point output) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro index _
    apply Finset.sum_congr rfl
    intro output _
    ring
  have hinverse := hpositive.inv.isHermitian.isSymm
  have hraise :
      (∑ index, ∑ output, partialDerivative index function point *
        ((base point)⁻¹ index output * coordinateHessian base function point direction output)) =
      ∑ output, coordinateHessian base function point direction output * coordinateGradient base function point output := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro output _
    simp only [coordinateGradient, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro index _
    rw [hinverse.apply output index]
    ring
  simp only [add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  simp only [mul_assoc] at hcancel hraise
  rw [hcancel, hraise]
  simp only [← Finset.mul_sum]
  ring

theorem partialDerivative_coordinateFluxWeight (base : TensorField) (lapse : ℝ → ℝ)
    (height value function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hlapse : ContDiff ℝ ∞ lapse) (hlapsePositive : ∀ time, 0 < lapse time) (hmonotone : Monotone lapse)
    (hbase : ContDiffAt ℝ 2 base point) (hpositive : ∀ᶠ other in 𝓝 point, (base other).PosDef)
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first))
    (hfunction : ContDiffAt ℝ 2 function point) (hvalue : ContDiffAt ℝ 1 value point)
    (hequation : ∀ᶠ other in 𝓝 point,
      heightResidual lapse (WarpedGraph.gradientPairing base function function other) (height other) = value other)
    (direction : SpatialIndex) :
    partialDerivative direction (coordinateFluxWeight base lapse height function) point =
      logarithmicSlope lapse (height point) * coordinateAxialCoefficient base lapse height function point *
        coordinateFluxWeight base lapse height function point * partialDerivative direction value point -
      ((logarithmicSlope lapse (height point) + 4) /
        normSquareResponse lapse (height point) (WarpedGraph.gradientPairing base function function point)) *
          coordinateFluxWeight base lapse height function point ^ 3 *
            ∑ index, coordinateHessian base function point direction index * coordinateGradient base function point index := by
  have hbaseOne : ContDiffAt ℝ 1 base point := hbase.of_le (by norm_num)
  have hnorm := coordinateSquaredSlope_differentiable base function hbaseOne hpositive.self_of_nhds hfunction
  have hnonnegative : ∀ᶠ other in 𝓝 point, 0 ≤ WarpedGraph.gradientPairing base function function other :=
    hpositive.mono fun other hother => coordinateSquaredSlope_nonneg base function hother
  have hweight := hasFDerivAt_fluxWeight_of_normSquare_equation lapse hlapse hlapsePositive hmonotone
    height value (WarpedGraph.gradientPairing base function function)
      (hvalue.differentiableAt one_ne_zero) hnorm hnonnegative hequation
  change fderiv ℝ (fun other => normSquareFluxWeight lapse (height other)
    (WarpedGraph.gradientPairing base function function other)) point (spatialDirection direction) = _
  rw [hweight.fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  change _ * partialDerivative direction value point - _ *
    partialDerivative direction (WarpedGraph.gradientPairing base function function) point = _
  rw [partialDerivative_coordinateSquaredSlope base function hbaseOne hpositive.self_of_nhds hsymmetric hfunction]
  unfold coordinateAxialCoefficient coordinateFluxWeight
  ring

theorem coordinateScalarFlux_covariantDivergence (base : TensorField) (lapse : ℝ → ℝ)
    (height value function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hlapse : ContDiff ℝ ∞ lapse) (hlapsePositive : ∀ time, 0 < lapse time) (hmonotone : Monotone lapse)
    (hbase : ContDiffAt ℝ 2 base point) (hpositive : ∀ᶠ other in 𝓝 point, (base other).PosDef)
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first))
    (hfunction : ContDiffAt ℝ 2 function point) (hvalue : ContDiffAt ℝ 1 value point)
    (hequation : ∀ᶠ other in 𝓝 point,
      heightResidual lapse (WarpedGraph.gradientPairing base function function other) (height other) = value other) :
    (∑ index, WarpedGraph.vectorDerivative base (coordinateScalarFlux base lapse height function) point index index) =
      coordinateFluxWeight base lapse height function point *
        (∑ first, ∑ second, coordinateCoupledPrincipal base lapse height function point first second *
          coordinateHessian base function point first second) +
        coordinateFluxWeight base lapse height function point * logarithmicSlope lapse (height point) *
          coordinateAxialCoefficient base lapse height function point * WarpedGraph.gradientPairing base value function point := by
  have hbaseOne : ContDiffAt ℝ 1 base point := hbase.of_le (by norm_num)
  have hgradient := contDiffAt_coordinateGradient_order 1 hbaseOne hfunction hpositive.self_of_nhds.det_pos.ne'
  have hcomponent (index : SpatialIndex) := (contDiffAt_pi.mp hgradient index).differentiableAt one_ne_zero
  have hnorm := coordinateSquaredSlope_differentiable base function hbaseOne hpositive.self_of_nhds hfunction
  have hweight := hasFDerivAt_fluxWeight_of_normSquare_equation lapse hlapse hlapsePositive hmonotone
    height value (WarpedGraph.gradientPairing base function function)
      (hvalue.differentiableAt one_ne_zero) hnorm
      (hpositive.mono fun other hother => coordinateSquaredSlope_nonneg base function hother) hequation
  have hproduct (direction output : SpatialIndex) :
      WarpedGraph.vectorDerivative base (coordinateScalarFlux base lapse height function) point direction output =
        coordinateFluxWeight base lapse height function point *
          WarpedGraph.vectorDerivative base (coordinateGradient base function) point direction output +
        partialDerivative direction (coordinateFluxWeight base lapse height function) point *
          coordinateGradient base function point output := by
    have hconnection :
        (∑ index, coordinateChristoffel base point output direction index *
          (coordinateFluxWeight base lapse height function point * coordinateGradient base function point index)) =
        coordinateFluxWeight base lapse height function point *
          (∑ index, coordinateChristoffel base point output direction index *
            coordinateGradient base function point index) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro index _
      ring
    unfold WarpedGraph.vectorDerivative coordinateScalarFlux
    simp only [Pi.smul_apply, smul_eq_mul]
    have hregular : DifferentiableAt ℝ (coordinateFluxWeight base lapse height function) point := hweight.differentiableAt
    rw [partialDerivative_mul hregular (hcomponent output)]
    rw [hconnection]
    ring
  simp_rw [hproduct, gradient_covariantDerivative base function hbaseOne hpositive.self_of_nhds hsymmetric hfunction,
    partialDerivative_coordinateFluxWeight base lapse height value function hlapse hlapsePositive hmonotone
      hbase hpositive hsymmetric hfunction hvalue hequation]
  let weight := coordinateFluxWeight base lapse height function point
  let coefficient := (logarithmicSlope lapse (height point) + 4) /
    normSquareResponse lapse (height point) (WarpedGraph.gradientPairing base function function point)
  let sourceCoefficient := logarithmicSlope lapse (height point) *
    coordinateAxialCoefficient base lapse height function point
  let slope := coordinateGradient base function point
  let hessian := coordinateHessian base function point
  have hprincipal (first second : SpatialIndex) :
      coordinateCoupledPrincipal base lapse height function point first second =
        (base point)⁻¹ first second - coefficient * weight ^ 2 * slope first * slope second := by
    simp only [coordinateCoupledPrincipal, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec, Matrix.of_apply, smul_eq_mul, coefficient, weight, slope]
    ring
  have hrow (first : SpatialIndex) :
      weight * (∑ second, (base point)⁻¹ first second * hessian first second) +
        (logarithmicSlope lapse (height point) *
          coordinateAxialCoefficient base lapse height function point * weight * partialDerivative first value point -
          coefficient * weight ^ 3 * ∑ second, hessian first second * slope second) * slope first =
      weight * (∑ second, ((base point)⁻¹ first second -
        coefficient * weight ^ 2 * slope first * slope second) * hessian first second) +
          weight * sourceCoefficient * (partialDerivative first value point * slope first) := by
    have hquadratic :
        weight * (∑ second, (base point)⁻¹ first second * hessian first second) -
          coefficient * weight ^ 3 * (∑ second, hessian first second * slope second) * slope first =
        weight * (∑ second, ((base point)⁻¹ first second -
          coefficient * weight ^ 2 * slope first * slope second) * hessian first second) := by
      simp only [Finset.mul_sum, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
      simp only [← Finset.sum_sub_distrib]
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro second _
      ring
    calc
      _ = (weight * (∑ second, (base point)⁻¹ first second * hessian first second) -
            coefficient * weight ^ 3 * (∑ second, hessian first second * slope second) * slope first) +
          weight * sourceCoefficient * (partialDerivative first value point * slope first) := by
        dsimp only [sourceCoefficient]
        ring
      _ = _ := by rw [hquadratic]
  change (∑ first, (weight * (∑ second, (base point)⁻¹ first second * hessian first second) +
      (logarithmicSlope lapse (height point) *
        coordinateAxialCoefficient base lapse height function point * weight * partialDerivative first value point -
        coefficient * weight ^ 3 * ∑ second, hessian first second * slope second) * slope first)) = _
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  change weight * (∑ first, ∑ second,
      ((base point)⁻¹ first second - coefficient * weight ^ 2 * slope first * slope second) *
        hessian first second) +
      weight * sourceCoefficient * (∑ first, partialDerivative first value point * slope first) = _
  simp_rw [hprincipal]
  change weight * (∑ first, ∑ second,
      ((base point)⁻¹ first second - coefficient * weight ^ 2 * slope first * slope second) *
        hessian first second) +
      weight * sourceCoefficient * (∑ first, partialDerivative first value point * slope first) =
    weight * (∑ first, ∑ second,
      ((base point)⁻¹ first second - coefficient * weight ^ 2 * slope first * slope second) *
        hessian first second) +
      weight * logarithmicSlope lapse (height point) * coordinateAxialCoefficient base lapse height function point *
        (∑ first, partialDerivative first value point * slope first)
  dsimp only [sourceCoefficient]
  ring

theorem coordinateScalarFlux_loweredDivergence (base : TensorField) (lapse : ℝ → ℝ)
    (height value function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hlapse : ContDiff ℝ ∞ lapse) (hlapsePositive : ∀ time, 0 < lapse time) (hmonotone : Monotone lapse)
    (hbase : ContDiffAt ℝ 2 base point) (hpositive : ∀ᶠ other in 𝓝 point, (base other).PosDef)
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first))
    (hfunction : ContDiffAt ℝ 2 function point) (hvalue : ContDiffAt ℝ 1 value point)
    (hequation : ∀ᶠ other in 𝓝 point,
      heightResidual lapse (WarpedGraph.gradientPairing base function function other) (height other) = value other) :
    WarpedGraph.covectorDivergence base
        (WarpedGraph.tensorVectorCovector base (coordinateScalarFlux base lapse height function)) point =
      coordinateFluxWeight base lapse height function point *
        (∑ first, ∑ second, coordinateCoupledPrincipal base lapse height function point first second *
          coordinateHessian base function point first second) +
        coordinateFluxWeight base lapse height function point * logarithmicSlope lapse (height point) *
          coordinateAxialCoefficient base lapse height function point * WarpedGraph.gradientPairing base value function point := by
  have hbaseOne : ContDiffAt ℝ 1 base point := hbase.of_le (by norm_num)
  have hgradient := contDiffAt_coordinateGradient_order 1 hbaseOne hfunction hpositive.self_of_nhds.det_pos.ne'
  have hnorm := coordinateSquaredSlope_differentiable base function hbaseOne hpositive.self_of_nhds hfunction
  have hweight := hasFDerivAt_fluxWeight_of_normSquare_equation lapse hlapse hlapsePositive hmonotone
    height value (WarpedGraph.gradientPairing base function function)
      (hvalue.differentiableAt one_ne_zero) hnorm
      (hpositive.mono fun other hother => coordinateSquaredSlope_nonneg base function hother) hequation
  have hbaseEntry (first second : SpatialIndex) :
      DifferentiableAt ℝ (fun other => base other first second) point :=
    ((tensorEntryMap first second).contDiff.contDiffAt.comp point hbaseOne).differentiableAt one_ne_zero
  have hfluxEntry (output : SpatialIndex) :
      DifferentiableAt ℝ (fun other => coordinateScalarFlux base lapse height function other output) point := by
    have hregular : DifferentiableAt ℝ (coordinateFluxWeight base lapse height function) point := hweight.differentiableAt
    simpa only [coordinateScalarFlux, Pi.smul_apply, smul_eq_mul] using
      hregular.fun_mul ((contDiffAt_pi.mp hgradient output).differentiableAt one_ne_zero)
  rw [covectorDivergence_loweredVector base _ hpositive.self_of_nhds hsymmetric hbaseEntry hfluxEntry]
  exact coordinateScalarFlux_covariantDivergence base lapse height value function hlapse hlapsePositive
    hmonotone hbase hpositive hsymmetric hfunction hvalue hequation

end

end JSPPenrose.CoupledWarp
