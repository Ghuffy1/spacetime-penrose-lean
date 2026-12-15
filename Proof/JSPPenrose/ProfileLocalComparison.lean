module

public import JSPPenrose.CapillaryComparisonEllipticity
public import JSPPenrose.CoupledCompactSource
public import JSPPenrose.EllipticMaximum

/-! Fixed-profile residual bounds at an interior maximum of the difference. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter Matrix Metric Set
open scoped BigOperators ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise

private theorem viscous_principal_positive
    (base : TensorField) (height scalar : SpatialPoint → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (viscosity : ℝ) (hviscosity : 0 ≤ viscosity)
    {point : SpatialPoint} (hpositive : (base point).PosDef) :
    (coordinateViscousCoupledPrincipal base (profileLapse scale) height scalar viscosity point).PosDef := by
  by_cases hzero : (fun index => partialDerivative index scalar point) = 0
  · have hnorm := (coordinateSquaredSlope_eq_zero_iff base scalar hpositive).mpr hzero
    have hweight : 0 < coordinateFluxWeight base (profileLapse scale) height scalar point :=
      div_pos (profileLapse_pos scale _) (Real.sqrt_pos.mpr (by
        have hnormNonnegative := coordinateSquaredSlope_nonneg base scalar hpositive
        positivity))
    have hsum : coordinateFluxWeight base (profileLapse scale) height scalar point + viscosity ≠ 0 :=
      (add_pos_of_pos_of_nonneg hweight hviscosity).ne'
    have hequal : coordinateViscousCoupledPrincipal base (profileLapse scale) height scalar viscosity point =
        (base point)⁻¹ := by
      rw [coordinateViscousCoupledPrincipal,
        coordinatePrincipal_eq_inverse_of_zero_slope base (profileLapse scale) height scalar hpositive hnorm]
      rw [← add_smul, smul_smul, inv_mul_cancel₀ hsum, one_smul]
    rw [hequal]
    exact hpositive.inv
  · let operator := Elliptic.matrixCLM ((base point)⁻¹)
    have hupper (vector : CartesianPoint) :
        vector ⬝ᵥ ((base point)⁻¹ *ᵥ vector) ≤ ‖operator‖ * (vector ⬝ᵥ vector) := by
      have h := (real_inner_le_norm (WithLp.toLp 2 vector) (operator (WithLp.toLp 2 vector))).trans
        (mul_le_mul_of_nonneg_left (operator.le_opNorm (WithLp.toLp 2 vector)) (norm_nonneg _))
      have hnorm : ‖(WithLp.toLp 2 vector : SpatialPoint)‖ ^ 2 = vector ⬝ᵥ vector := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp only [PiLp.toLp_apply, dotProduct, pow_two]
      have hquadratic : inner ℝ (WithLp.toLp 2 vector) (operator (WithLp.toLp 2 vector)) =
          vector ⬝ᵥ ((base point)⁻¹ *ᵥ vector) := by
        simpa only [operator, Elliptic.matrixCLM] using
          Matrix.inner_toEuclideanCLM ((base point)⁻¹) (WithLp.toLp 2 vector) (WithLp.toLp 2 vector)
      calc
        _ = inner ℝ (WithLp.toLp 2 vector) (operator (WithLp.toLp 2 vector)) := hquadratic.symm
        _ ≤ ‖operator‖ * ‖(WithLp.toLp 2 vector : SpatialPoint)‖ ^ 2 := by
          nlinarith only [h]
        _ = _ := by rw [hnorm]
    exact (coordinate_viscous_principal_bounds base (profileLapse scale) height scalar
      hpositive (profileLapse_pos scale) (profileLapse_monotone hscale.le) viscosity hviscosity
      hzero ‖operator‖ (norm_nonneg _) hupper).1

private theorem principal_trace_at_maximum
    (base : TensorField) (height scalar : SpatialPoint → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (viscosity : ℝ) (hviscosity : 0 ≤ viscosity)
    {point : SpatialPoint} (hpositive : (base point).PosDef)
    (difference : SpatialPoint → ℝ) (hC2 : ContDiffAt ℝ 2 difference point)
    (hmaximum : IsLocalMax difference point) :
    (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      coordinateViscousCoupledPrincipal base (profileLapse scale) height scalar viscosity point row column *
        fderiv ℝ (fderiv ℝ difference) point (spatialDirection row) (spatialDirection column)) ≤ 0 := by
  let matrix := coordinateViscousCoupledPrincipal base (profileLapse scale) height scalar viscosity point
  have hmatrix := viscous_principal_positive base height scalar scale hscale viscosity hviscosity hpositive
  have hdouble := Matrix.nonsing_inv_nonsing_inv matrix (isUnit_iff_ne_zero.mpr hmatrix.det_pos.ne')
  have hsymmetric : (Elliptic.matrixCLM matrix : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric := by
    have h := coordinatePrincipal_symmetric (metric := fun _ => matrix⁻¹)
      (point := point) hmatrix.inv
    simpa only [coordinatePrincipal, hdouble] using h
  have hnonnegative (vector : SpatialPoint) : 0 ≤ inner ℝ (Elliptic.matrixCLM matrix vector) vector := by
    rw [real_inner_comm, Elliptic.matrixCLM, Matrix.inner_toEuclideanCLM]
    simpa only [star_trivial] using hmatrix.posSemidef.dotProduct_mulVec_nonneg (fun index => vector index)
  have htrace := Elliptic.traceHessian_nonpos_of_isLocalMax hsymmetric hnonnegative hC2 hmaximum
  rwa [Elliptic.traceHessian_matrixCLM] at htrace

private theorem second_difference
    (first second : SpatialPoint → ℝ) {point : SpatialPoint}
    (hfirst : ContDiffAt ℝ 2 first point) (hsecond : ContDiffAt ℝ 2 second point)
    (row column : SpatialIndex) :
    fderiv ℝ (fderiv ℝ (fun other => first other - second other)) point
        (spatialDirection row) (spatialDirection column) =
      partialDerivative row (partialDerivative column first) point -
        partialDerivative row (partialDerivative column second) point := by
  have h := congrArg (fun derivative : ContinuousMultilinearMap ℝ
    (fun _ : Fin 2 => SpatialPoint) ℝ => derivative ![spatialDirection row, spatialDirection column])
      (iteratedFDeriv_sub_apply hfirst hsecond)
  have subEq : (fun x => first x - second x) = first - second := by
    funext x
    rfl
  rw [subEq]
  simpa only [iteratedFDeriv_two_apply, sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Elliptic.secondPartial_eq_fderiv_fderiv hfirst,
    Elliptic.secondPartial_eq_fderiv_fderiv hsecond] using h

theorem profile_residual_at_local_maximum
    (base tensor : TensorField) (prescribed : SpatialPoint → ℝ)
    (first second firstHeight secondHeight : SpatialPoint → ℝ) (point : SpatialPoint)
    (hfirstAt : ContDiffAt ℝ 2 first point) (hsecondAt : ContDiffAt ℝ 2 second point)
    (hpositive : (base point).PosDef)
    (scale : ℝ) (hscale : 0 < scale) (viscosity capillarity : ℝ)
    (hviscosity : 0 ≤ viscosity) (allowance : ℝ)
    (hfirstHeight : heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing base first first point) (firstHeight point) = prescribed point)
    (hsecondHeight : heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing base second second point) (secondHeight point) = prescribed point)
    (hfirstEquation : capillarity * first point - allowance ≤
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        coordinateCoupledPrincipal base (profileLapse scale) firstHeight first point row column *
          (tensor point row column + coordinateFluxWeight base (profileLapse scale) firstHeight first point *
            coordinateHessian base first point row column)) + viscosity *
        (∑ row : SpatialIndex, ∑ column : SpatialIndex,
          (base point)⁻¹ row column * coordinateHessian base first point row column))
    (hsecondEquation :
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        coordinateCoupledPrincipal base (profileLapse scale) secondHeight second point row column *
          (tensor point row column + coordinateFluxWeight base (profileLapse scale) secondHeight second point *
            coordinateHessian base second point row column)) + viscosity *
        (∑ row : SpatialIndex, ∑ column : SpatialIndex,
          (base point)⁻¹ row column * coordinateHessian base second point row column) ≤ capillarity * second point)
    (hlocal : IsLocalMax (fun other => first other - second other) point) :
    capillarity * (first point - second point) ≤ allowance := by
  let difference := fun other => first other - second other
  have hfirstDerivative := hlocal.hasFDerivAt_eq_zero
    ((hfirstAt.differentiableAt (by norm_num)).hasFDerivAt.sub
      (hsecondAt.differentiableAt (by norm_num)).hasFDerivAt)
  have hpartials (index : SpatialIndex) : partialDerivative index first point =
      partialDerivative index second point := by
    have h := congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection index))
      hfirstDerivative
    simpa only [partialDerivative, sub_apply, zero_apply, sub_eq_zero] using h
  have hraised : coordinateGradient base first point = coordinateGradient base second point := by
    funext index
    simp only [coordinateGradient, hpartials]
  have hnorm : WarpedGraph.gradientPairing base first first point =
      WarpedGraph.gradientPairing base second second point := by
    simp only [WarpedGraph.gradientPairing, hpartials, hraised]
  have hheight : firstHeight point = secondHeight point := by
    apply (heightResidual_strictMono (profileLapse scale)
      (fun time => (profileLapse_pos scale time).le) (profileLapse_monotone hscale.le)
      (coordinateSquaredSlope_nonneg base first (hpositive))).injective
    have hsecondValue := hsecondHeight
    rw [← hnorm] at hsecondValue
    exact (hfirstHeight).trans hsecondValue.symm
  have hweight : coordinateFluxWeight base (profileLapse scale) firstHeight first point =
      coordinateFluxWeight base (profileLapse scale) secondHeight second point := by
    simp only [coordinateFluxWeight, hheight, hnorm]
  have hprincipal : coordinateCoupledPrincipal base (profileLapse scale) firstHeight first point =
      coordinateCoupledPrincipal base (profileLapse scale) secondHeight second point := by
    simp only [coordinateCoupledPrincipal, hheight, hnorm, hweight, hraised]
  let weight := coordinateFluxWeight base (profileLapse scale) firstHeight first point
  let principal := coordinateCoupledPrincipal base (profileLapse scale) firstHeight first point
  let hessian := fun row column => partialDerivative row (partialDerivative column first) point -
    partialDerivative row (partialDerivative column second) point
  have hweightPositive : 0 < weight := div_pos (profileLapse_pos scale _)
    (Real.sqrt_pos.mpr (by
      have hs := coordinateSquaredSlope_nonneg base first (hpositive)
      positivity))
  have hnormalizer : 0 < weight + viscosity := add_pos_of_pos_of_nonneg hweightPositive hviscosity
  have htrace := principal_trace_at_maximum base firstHeight first scale hscale viscosity hviscosity
    (hpositive) difference (hfirstAt.sub hsecondAt) hlocal
  change (∑ row : SpatialIndex, ∑ column : SpatialIndex,
    coordinateViscousCoupledPrincipal base (profileLapse scale) firstHeight first viscosity point row column *
      fderiv ℝ (fderiv ℝ (fun other => first other - second other)) point
        (spatialDirection row) (spatialDirection column)) ≤ 0 at htrace
  simp_rw [second_difference first second hfirstAt hsecondAt] at htrace
  have hnormalize :
      (weight + viscosity) * (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        coordinateViscousCoupledPrincipal base (profileLapse scale) firstHeight first viscosity point row column *
          hessian row column) =
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        principal row column * (weight * hessian row column)) +
        viscosity * (∑ row : SpatialIndex, ∑ column : SpatialIndex,
          (base point)⁻¹ row column * hessian row column) := by
    have hterm (row column : SpatialIndex) :
        (weight + viscosity) *
          (coordinateViscousCoupledPrincipal base (profileLapse scale) firstHeight first viscosity point row column *
            hessian row column) =
        principal row column * (weight * hessian row column) +
          viscosity * ((base point)⁻¹ row column * hessian row column) := by
      change (weight + viscosity) *
        ((weight + viscosity)⁻¹ * (weight * principal row column + viscosity * (base point)⁻¹ row column) *
          hessian row column) = _
      field_simp [hnormalizer.ne']
      <;> ring
    simp_rw [Finset.mul_sum, hterm]
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hfirstPDE := hfirstEquation
  have hsecondPDE := hsecondEquation
  rw [← hweight, ← hprincipal] at hsecondPDE
  have hessianDifference (row column : SpatialIndex) :
      coordinateHessian base first point row column - coordinateHessian base second point row column =
        hessian row column := by
    simp only [coordinateHessian, hpartials, hessian]
    ring
  have hdifferencePDE :
      capillarity * difference point - allowance ≤
      (∑ row : SpatialIndex, ∑ column : SpatialIndex, principal row column * (weight * hessian row column)) +
        viscosity * (∑ row : SpatialIndex, ∑ column : SpatialIndex,
          (base point)⁻¹ row column * hessian row column) := by
    have hterm (row column : SpatialIndex) :
        principal row column * (tensor point row column + weight * coordinateHessian base first point row column) -
          principal row column * (tensor point row column + weight * coordinateHessian base second point row column) =
        principal row column * (weight * hessian row column) := by
      rw [← hessianDifference row column]
      ring
    have hlinearTerm (row column : SpatialIndex) :
        (base point)⁻¹ row column * coordinateHessian base first point row column -
          (base point)⁻¹ row column * coordinateHessian base second point row column =
        (base point)⁻¹ row column * hessian row column := by
      rw [← mul_sub, hessianDifference row column]
    have h := sub_le_sub hfirstPDE hsecondPDE
    have hsubtract (a b c d : ℝ) : (a + viscosity * b) - (c + viscosity * d) =
        (a - c) + viscosity * (b - d) := by ring
    rw [hsubtract] at h
    dsimp only [principal,weight] at hterm
    simp only [← Finset.sum_sub_distrib, hterm, hlinearTerm] at h
    have hleft : (capillarity * first point - allowance) - capillarity * second point =
        capillarity * difference point - allowance := by
      dsimp only [difference]
      ring
    rw [hleft] at h
    exact h
  have hnonpositive := mul_nonpos_of_nonneg_of_nonpos hnormalizer.le htrace
  change (weight + viscosity) * (∑ row : SpatialIndex, ∑ column : SpatialIndex,
    coordinateViscousCoupledPrincipal base (profileLapse scale) firstHeight first viscosity point row column *
      hessian row column) ≤ 0 at hnonpositive
  rw [hnormalize] at hnonpositive
  have hbound := hdifferencePDE.trans hnonpositive
  change capillarity * (first point - second point) - allowance ≤ 0 at hbound
  linarith

theorem profile_equations_at_local_maximum
    (base tensor : TensorField) (prescribed : SpatialPoint → ℝ)
    (first second firstHeight secondHeight : SpatialPoint → ℝ) (point : SpatialPoint)
    (hfirstAt : ContDiffAt ℝ 2 first point) (hsecondAt : ContDiffAt ℝ 2 second point)
    (hpositive : (base point).PosDef)
    (scale : ℝ) (hscale : 0 < scale) (viscosity capillarity : ℝ)
    (hviscosity : 0 ≤ viscosity) (hcapillarity : 0 < capillarity)
    (hfirstHeight : heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing base first first point) (firstHeight point) = prescribed point)
    (hsecondHeight : heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing base second second point) (secondHeight point) = prescribed point)
    (hfirstEquation :
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        coordinateCoupledPrincipal base (profileLapse scale) firstHeight first point row column *
          (tensor point row column + coordinateFluxWeight base (profileLapse scale) firstHeight first point *
            coordinateHessian base first point row column)) + viscosity *
        (∑ row : SpatialIndex, ∑ column : SpatialIndex,
          (base point)⁻¹ row column * coordinateHessian base first point row column) = capillarity * first point)
    (hsecondEquation :
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        coordinateCoupledPrincipal base (profileLapse scale) secondHeight second point row column *
          (tensor point row column + coordinateFluxWeight base (profileLapse scale) secondHeight second point *
            coordinateHessian base second point row column)) + viscosity *
        (∑ row : SpatialIndex, ∑ column : SpatialIndex,
          (base point)⁻¹ row column * coordinateHessian base second point row column) = capillarity * second point)
    (hlocal : IsLocalMax (fun other => first other - second other) point) :
    first point ≤ second point := by
  have hbound := profile_residual_at_local_maximum base tensor prescribed first second
    firstHeight secondHeight point hfirstAt hsecondAt hpositive scale hscale viscosity capillarity
    hviscosity 0 hfirstHeight hsecondHeight
    (by simpa only [sub_zero] using hfirstEquation.ge) hsecondEquation.le hlocal
  have hnonpositive : first point - second point ≤ 0 := by
    nlinarith only [hbound, hcapillarity]
  exact sub_nonpos.mp hnonpositive

end

end JSPPenrose.CoupledWarp
