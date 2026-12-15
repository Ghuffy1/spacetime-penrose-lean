module

public import JSPPenrose.CoupledViscousAlignedContact
public import JSPPenrose.CoupledViscousCoordinatePrincipal
public import JSPPenrose.CompactRotatedCoefficients
public import JSPPenrose.CoupledCompactSource
public import JSPPenrose.LogarithmicTwoPointBound
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
The compact-coordinate logarithmic comparison uses the actual positive
two-point maximum. The scalar boundary barrier remains an explicit input.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter Set Matrix
open scoped Topology ContDiff NNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EuclideanContactAlignment

private theorem logarithmic_cost_derivatives (B k r : ℝ) (hB : 0 < B) (hk : 0 < k) (hr : 0 ≤ r) :
    ContDiffAt ℝ 2 (fun distance => Real.log (1 + B * distance) / k) r ∧
      deriv (fun distance => Real.log (1 + B * distance) / k) r = B / (k * (1 + B * r)) ∧
      fderiv ℝ (fderiv ℝ (fun distance => Real.log (1 + B * distance) / k)) r 1 1 =
        -k * (B / (k * (1 + B * r))) ^ 2 := by
  let cost : ℝ → ℝ := fun distance => Real.log (1 + B * distance) / k
  let slope : ℝ → ℝ := fun distance => B / (k * (1 + B * distance))
  have hargument : 0 < 1 + B * r := by positivity
  have hinner : HasDerivAt (fun distance : ℝ => 1 + B * distance) B r := by
    simpa +instances only [id_eq,mul_one] using! ((hasDerivAt_id r).const_mul B).const_add 1
  have hfirst : HasDerivAt cost (slope r) r := by
    have h := (hinner.log hargument.ne').div_const k
    apply h.congr_deriv
    dsimp only [slope]
    field_simp [hk.ne', hargument.ne']
    <;> ring
  have hargumentSmooth : ContDiffAt ℝ 2 (fun distance : ℝ => 1 + B * distance) r :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  have hsmooth : ContDiffAt ℝ 2 cost r :=
    (hargumentSmooth.log hargument.ne').div_const k
  have hslope : HasDerivAt slope (-k * (slope r) ^ 2) r := by
    have h := (hasDerivAt_const r B).fun_div (hinner.const_mul k) (mul_ne_zero hk.ne' hargument.ne')
    have hfunction : (fun other : ℝ => B / (k * (1 + B * other))) = slope := rfl
    rw [hfunction] at h
    apply h.congr_deriv
    dsimp only [slope]
    field_simp [hk.ne', hargument.ne']
    <;> ring
  have hnear : deriv cost =ᶠ[𝓝 r] slope := by
    filter_upwards [hinner.continuousAt (lt_mem_nhds hargument)] with other hother
    have hinnerOther : HasDerivAt (fun distance : ℝ => 1 + B * distance) B other := by
      simpa +instances only [id_eq,mul_one] using! ((hasDerivAt_id other).const_mul B).const_add 1
    have h := (hinnerOther.log hother.ne').div_const k
    change deriv cost other = slope other
    rw [h.deriv]
    dsimp only [slope]
    field_simp [hk.ne', hother.ne']
    <;> ring
  refine ⟨hsmooth, hfirst.deriv, ?_⟩
  have hsecond := (hslope.congr_of_eventuallyEq hnear).deriv
  have hiterated : iteratedDeriv 2 cost r = -k * (slope r) ^ 2 := by
    change iteratedDeriv (1 + 1) cost r = _
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hsecond
  simpa only [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_two_apply, cost, slope] using hiterated

private theorem profile_axial_contact_lower
    (scale lower upper valueCap value q : ℝ) (hscale : 4 ≤ scale)
    (hlower : 0 < lower) (hupper : 0 < upper) (hcap : 0 ≤ valueCap)
    (hvalue : value ≤ valueCap) (hq : 0 ≤ q)
    (matrix : AxialSchur.Matrix3) (hmatrix : matrix.PosDef)
    (hmatrixUpper : ∀ vector : AxialSchur.Vector3,
      vector ⬝ᵥ (matrix *ᵥ vector) ≤ upper * (vector ⬝ᵥ vector)) :
    lower * (4 / ((4 + scale) * (1 + Real.exp (8 * valueCap)))) / (1 + Real.sqrt upper) ≤
      (lower * profileMatrixAxial scale (by linarith) matrix value (q • Pi.single 0 1)) * (1 + q) := by
  let covector : AxialSchur.Vector3 := q • Pi.single 0 1
  let normSq := covector ⬝ᵥ (matrix *ᵥ covector)
  let weight := profileMatrixAxial scale (by linarith) matrix value covector
  let axialLower := 4 / ((4 + scale) * (1 + Real.exp (8 * valueCap)))
  have hnorm : 0 ≤ normSq := by
    simpa only [normSq, star_trivial] using hmatrix.posSemidef.dotProduct_mulVec_nonneg covector
  have hnormUpper : normSq ≤ upper * q ^ 2 := by
    have h := hmatrixUpper covector
    simpa [normSq, covector, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_succ, pow_two] using h
  have hsqrt : Real.sqrt normSq ≤ Real.sqrt upper * q := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) hq, ?_⟩
    rw [mul_pow, Real.sq_sqrt hupper.le]
    exact hnormUpper
  have hweight : 0 < weight := by
    change 0 < 4 / ((1 + profileLapse scale
      (profileHeight scale (by linarith) (value, Real.sqrt normSq)) ^ 2 * normSq) *
        normSquareResponse (profileLapse scale)
          (profileHeight scale (by linarith) (value, Real.sqrt normSq)) normSq)
    apply div_pos (by norm_num)
    exact mul_pos (by positivity) (normSquareResponse_pos (profileLapse scale)
      (profileLapse_pos scale) (profileLapse_monotone (by linarith)) _ _ hnorm)
  have hbound : axialLower / (1 + Real.sqrt normSq) ≤ weight := by
    have h := profileHeight_axial_lower_bound hscale hcap (value, Real.sqrt normSq) hvalue
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg normSq), axialCoefficient,
      heightDenominator, heightResponse, heightFraction, normSquareResponse,
      Real.sq_sqrt hnorm, profileMatrixAxial, normSquareAxialCoefficient, weight, axialLower, normSq] using h
  have hfirst : axialLower ≤ weight * (1 + Real.sqrt normSq) :=
    (div_le_iff₀ (by positivity)).mp hbound
  have hsecond : weight * (1 + Real.sqrt normSq) ≤
      weight * ((1 + Real.sqrt upper) * (1 + q)) := by
    apply mul_le_mul_of_nonneg_left _ hweight.le
    nlinarith only [hsqrt, Real.sqrt_nonneg upper, hq]
  have htotal := mul_le_mul_of_nonneg_left (hfirst.trans hsecond) hlower.le
  apply (div_le_iff₀ (by positivity : 0 < 1 + Real.sqrt upper)).mpr
  change lower * axialLower ≤ (lower * weight) * (1 + q) * (1 + Real.sqrt upper)
  nlinarith only [htotal]

theorem exists_coordinate_interior_contact_constants
    (base tensor : TensorField) (prescribed : SpatialPoint → ℝ)
    (region : Set SpatialPoint) (hcompact : IsCompact region) (hconvex : Convex ℝ region)
    (hnonempty : region.Nonempty)
    (hbase : ∀ point ∈ region, ContDiffAt ℝ 1 base point)
    (hprescribed : ∀ point ∈ region, ContDiffAt ℝ 1 prescribed point)
    (hpositive : ∀ point ∈ region, (base point).PosDef)
    (htensor : ContinuousOn tensor region) (scale loadBound : ℝ)
    (hscale : 4 ≤ scale) (hloadBound : 0 ≤ loadBound) :
    ∃ k delta : ℝ, 0 < k ∧ 0 < delta ∧ 2 * k * delta ≤ 1 ∧
      ∀ viscosity B : ℝ, 0 ≤ viscosity → 0 < B → 1 ≤ B * delta →
      ∀ height scalar load : SpatialPoint → ℝ,
      ContinuousOn scalar region →
      (∀ point ∈ interior region, ContDiffAt ℝ 2 scalar point) →
      (∀ point ∈ interior region,
        heightResidual (profileLapse scale) (WarpedGraph.gradientPairing base scalar scalar point)
          (height point) = prescribed point) →
      (∀ point ∈ interior region, |load point| ≤ loadBound) →
      (∀ point ∈ interior region,
        (∑ row : SpatialIndex, ∑ column : SpatialIndex,
          coordinateCoupledPrincipal base (profileLapse scale) height scalar point row column *
            (tensor point row column + coordinateFluxWeight base (profileLapse scale) height scalar point *
              coordinateHessian base scalar point row column)) + viscosity *
          (∑ row : SpatialIndex, ∑ column : SpatialIndex,
            (base point)⁻¹ row column * coordinateHessian base scalar point row column) = load point) →
      ∀ x ∈ interior region, ∀ y ∈ interior region, 0 < dist x y → dist x y < delta →
        IsLocalMax (fun pair : SpatialPoint × SpatialPoint => scalar pair.1 - scalar pair.2 -
          Real.log (1+B*dist pair.1 pair.2)/k) (x,y) →
        0 < scalar x - scalar y - Real.log (1+B*dist x y)/k → False := by
  have hscalePositive : 0 < scale := by linarith only [hscale]
  obtain ⟨lower, upper, variation, connection, hlower, hupper, hvariation, hconnection,
      hmetrics, hvariationBound, hconnectionBound⟩ := exists_compact_rotated_bounds base prescribed
        region hcompact hconvex hnonempty hbase hprescribed hpositive
  have hinverse : ∀ (rotation : Rotation) point, point ∈ region → ∀ vector : CartesianPoint,
      vector ⬝ᵥ ((rotatedMetric rotation base (rotation point))⁻¹ *ᵥ vector) ≤ upper * (vector ⬝ᵥ vector) :=
    fun rotation point hpoint vector => ((hmetrics rotation point hpoint).2 vector).2
  obtain ⟨sourceConstant, hsourceConstant, hsource⟩ := exists_compact_normalized_source_bound
    base tensor prescribed region hcompact htensor
    (fun point hpoint => (hprescribed point hpoint).continuousAt.continuousWithinAt)
    scale upper connection loadBound hscalePositive hupper hconnection hloadBound hpositive hinverse hconnectionBound
  have hprescribedContinuous : ContinuousOn prescribed region :=
    fun point hpoint => (hprescribed point hpoint).continuousAt.continuousWithinAt
  obtain ⟨valueBound, hvalueBound⟩ := hcompact.exists_bound_of_continuousOn hprescribedContinuous
  let valueCap : ℝ := |valueBound| + 1
  let axialLower : ℝ := 4 / ((4 + scale) * (1 + Real.exp (8 * valueCap)))
  let slopeFactor : ℝ := 1 + Real.sqrt upper
  let c : ℝ := lower * axialLower / slopeFactor
  have hvalueCap : 0 ≤ valueCap := by dsimp only [valueCap]; positivity
  have haxialLower : 0 < axialLower := by dsimp only [axialLower]; positivity
  have hslopeFactor : 0 < slopeFactor := by dsimp only [slopeFactor]; positivity
  have hc : 0 < c := div_pos (mul_pos hlower haxialLower) hslopeFactor
  obtain ⟨variationConstant, hvariationConstant, hcontact⟩ :=
    exists_viscous_aligned_contact_contradiction_constant scale hscalePositive lower upper hlower hupper.le
  let k : ℝ := (4 * sourceConstant + 1) / c
  let delta : ℝ := min (1 / (2 * k)) (1 / (2 * (variationConstant * variation ^ 2 + 1)))
  have hk : 0 < k := by dsimp only [k]; positivity
  have hdelta : 0 < delta := by dsimp only [delta]; positivity
  have hsmall : 2 * k * delta ≤ 1 := by
    calc
      2 * k * delta = delta * (2 * k) := by ring
      _ ≤ 1 := (le_div_iff₀ (by positivity : 0 < 2 * k)).mp
        (min_le_left (1 / (2 * k)) _)
  have hdominance : variationConstant * variation ^ 2 * delta + 4 * sourceConstant < c * k := by
    have hcoefficient : 0 ≤ variationConstant * variation ^ 2 := by positivity
    have h := mul_le_mul_of_nonneg_left
      (min_le_right (1 / (2 * k)) (1 / (2 * (variationConstant * variation ^ 2 + 1)))) hcoefficient
    have hratio : variationConstant * variation ^ 2 / (2 * (variationConstant * variation ^ 2 + 1)) < 1 := by
      apply (div_lt_one (by positivity)).mpr
      linarith only [hcoefficient]
    have hkIdentity : c * k = 4 * sourceConstant + 1 := by dsimp only [k]; field_simp [hc.ne']
    have hproduct : variationConstant * variation ^ 2 * delta ≤
        variationConstant * variation ^ 2 / (2 * (variationConstant * variation ^ 2 + 1)) := by
      simpa only [delta, mul_one_div] using h
    linarith only [hproduct, hratio, hkIdentity]
  refine ⟨k, delta, hk, hdelta, hsmall, ?_⟩
  intro viscosity B hviscosity hB hlarge height scalar load hscalar hscalarC2 hheight hload hequation
  intro x hx y hy hdist hdistSmall hmaximum _hpositiveMaximum
  have hxRegion := interior_subset hx
  have hyRegion := interior_subset hy
  have hne : x ≠ y := dist_pos.mp hdist
  let psi : ℝ → ℝ := fun distance => Real.log (1 + B * distance) / k
  let q : ℝ := B / (k * (1 + B * dist x y))
  have hcost := logarithmic_cost_derivatives B k (dist x y) hB hk (dist_nonneg)
  have hq : 1 ≤ q := logarithmic_comparison_slope_ge_one hB hk hdelta hlarge hsmall hdist.le hdistSmall.le
  have hqPositive : 0 < q := zero_lt_one.trans_le hq
  have hmaximum' : IsLocalMax (fun pair : SpatialPoint × SpatialPoint =>
      scalar pair.1 - scalar pair.2 - psi ‖pair.1 - pair.2‖) (x, y) := by
    simpa only [psi, dist_eq_norm] using hmaximum
  have hcost' : ContDiffAt ℝ 2 psi ‖x - y‖ := by simpa only [psi, dist_eq_norm] using hcost.1
  have hqOriginal : deriv psi ‖x - y‖ = q := by simpa only [psi, q, dist_eq_norm] using hcost.2.1
  obtain ⟨rotation, haxis⟩ := exists_rotation_to_axis (x - y) (sub_ne_zero.mpr hne)
  have haligned : ‖rotation x - rotation y‖⁻¹ • (rotation x - rotation y) = axis := by
    rw [← rotation.map_sub, rotation.norm_map, ← map_smul]
    exact haxis
  have hrotatedMaximum := twoPointMaximum_rotated rotation scalar psi x y hmaximum'
  have hpartials := contact_partials_aligned rotation scalar psi x y hne
    (hscalarC2 x hx) (hscalarC2 y hy) hcost' hmaximum'
    haxis
  let first : AxialSchur.Matrix3 := (rotatedMetric rotation base (rotation x))⁻¹
  let second : AxialSchur.Matrix3 := (rotatedMetric rotation base (rotation y))⁻¹
  let transformed := rotatedScalar rotation scalar
  have hfirstMetric := hmetrics rotation x hxRegion
  have hsecondMetric := hmetrics rotation y hyRegion
  have hqEquals : deriv psi ‖rotation x - rotation y‖ = q := by
    rw [← rotation.map_sub, rotation.norm_map]
    exact hqOriginal
  have hfirstPartial : (fun index => partialDerivative index transformed (rotation x)) = q • Pi.single 0 1 := by
    simpa only [transformed, hqOriginal] using hpartials.1
  have hsecondPartial : (fun index => partialDerivative index transformed (rotation y)) = q • Pi.single 0 1 := by
    simpa only [transformed, hqOriginal] using hpartials.2
  have hfirstSmooth : ContDiffAt ℝ 2 transformed (rotation x) := by
    have hscalarAt : ContDiffAt ℝ 2 scalar (rotation.symm (rotation x)) := by
      simpa only [rotation.symm_apply_apply] using hscalarC2 x hx
    have h := hscalarAt.comp (rotation x) rotation.symm.toContinuousLinearEquiv.contDiff.contDiffAt
    simpa only [transformed, rotatedScalar, Function.comp_def, rotation.symm_apply_apply] using h
  have hsecondSmooth : ContDiffAt ℝ 2 transformed (rotation y) := by
    have hscalarAt : ContDiffAt ℝ 2 scalar (rotation.symm (rotation y)) := by
      simpa only [rotation.symm_apply_apply] using hscalarC2 y hy
    have h := hscalarAt.comp (rotation y) rotation.symm.toContinuousLinearEquiv.contDiff.contDiffAt
    simpa only [transformed, rotatedScalar, Function.comp_def, rotation.symm_apply_apply] using h
  have hrotatedCost : ContDiffAt ℝ 2 psi ‖rotation x - rotation y‖ := by
    simpa only [← rotation.map_sub, rotation.norm_map] using hcost'
  have hlog : fderiv ℝ (fderiv ℝ psi) ‖rotation x - rotation y‖ 1 1 =
      -k * (deriv psi ‖rotation x - rotation y‖) ^ 2 := by
    rw [hqEquals, ← rotation.map_sub, rotation.norm_map]
    simpa only [psi, q, dist_eq_norm] using hcost.2.2
  have hvariationAt := hvariationBound rotation x hxRegion y hyRegion
  have hfirstRotated := rotatedMetric_positive rotation base (point := rotation x)
    (by simpa only [rotation.symm_apply_apply] using hpositive x hxRegion)
  have hsecondRotated := rotatedMetric_positive rotation base (point := rotation y)
    (by simpa only [rotation.symm_apply_apply] using hpositive y hyRegion)
  have hfirstDifferentiable : DifferentiableAt ℝ scalar (rotation.symm (rotation x)) := by
    simpa only [rotation.symm_apply_apply] using (hscalarC2 x hx).differentiableAt (by norm_num)
  have hsecondDifferentiable : DifferentiableAt ℝ scalar (rotation.symm (rotation y)) := by
    simpa only [rotation.symm_apply_apply] using (hscalarC2 y hy).differentiableAt (by norm_num)
  have hsourceFirst := hsource viscosity hviscosity rotation x hxRegion height scalar (hscalarC2 x hx)
    q hqPositive hfirstPartial (hheight x hx) (load x) (hload x hx) (hequation x hx)
  have hsourceSecond := hsource viscosity hviscosity rotation y hyRegion height scalar (hscalarC2 y hy)
    q hqPositive hsecondPartial (hheight y hy) (load y) (hload y hy) (hequation y hy)
  change |AxialSchur.coordinateContraction
    (coordinateViscousCoupledPrincipal (rotatedMetric rotation base) (profileLapse scale)
      (rotatedScalar rotation height) transformed viscosity (rotation x))
    (fderiv ℝ (fderiv ℝ transformed) (rotation x))| ≤ sourceConstant * (1 + q) at hsourceFirst
  change |AxialSchur.coordinateContraction
    (coordinateViscousCoupledPrincipal (rotatedMetric rotation base) (profileLapse scale)
      (rotatedScalar rotation height) transformed viscosity (rotation y))
    (fderiv ℝ (fderiv ℝ transformed) (rotation y))| ≤ sourceConstant * (1 + q) at hsourceSecond
  let covector : AxialSchur.Vector3 := q • Pi.single 0 1
  let firstWeight := profileMatrixViscousAxial scale hscalePositive first (prescribed x) covector viscosity
  let secondWeight := profileMatrixViscousAxial scale hscalePositive second (prescribed y) covector viscosity
  have hfirstHeight : heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing (rotatedMetric rotation base) transformed transformed (rotation x))
        (rotatedScalar rotation height (rotation x)) = prescribed x := by
    dsimp only [transformed]
    rw [metricSlope_rotated rotation base scalar (point := rotation x)
      (by simpa only [rotation.symm_apply_apply] using hpositive x hxRegion) hfirstDifferentiable]
    simpa only [rotatedScalar,Function.comp_apply,rotation.symm_apply_apply] using hheight x hx
  have hsecondHeight : heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing (rotatedMetric rotation base) transformed transformed (rotation y))
        (rotatedScalar rotation height (rotation y)) = prescribed y := by
    dsimp only [transformed]
    rw [metricSlope_rotated rotation base scalar (point := rotation y)
      (by simpa only [rotation.symm_apply_apply] using hpositive y hyRegion) hsecondDifferentiable]
    simpa only [rotatedScalar,Function.comp_apply,rotation.symm_apply_apply] using hheight y hy
  have hfirstOperator : coordinateViscousCoupledPrincipal (rotatedMetric rotation base) (profileLapse scale)
      (rotatedScalar rotation height) transformed viscosity (rotation x) =
        AxialSchur.modifiedMatrix first firstWeight := by
    rw [coordinateViscousPrincipal_eq_schur_of_aligned_slope (rotatedMetric rotation base)
      (profileLapse scale) (rotatedScalar rotation height) transformed hfirstRotated
      (profileLapse_pos scale) (profileLapse_monotone hscalePositive.le) q viscosity hqPositive.ne' hviscosity hfirstPartial]
    rw [coordinateViscousAxial_eq_profileMatrix (rotatedMetric rotation base) (rotatedScalar rotation height)
      (fun _ => prescribed x) transformed hfirstRotated scale viscosity hscalePositive hfirstHeight, hfirstPartial]
  have hsecondOperator : coordinateViscousCoupledPrincipal (rotatedMetric rotation base) (profileLapse scale)
      (rotatedScalar rotation height) transformed viscosity (rotation y) =
        AxialSchur.modifiedMatrix second secondWeight := by
    rw [coordinateViscousPrincipal_eq_schur_of_aligned_slope (rotatedMetric rotation base)
      (profileLapse scale) (rotatedScalar rotation height) transformed hsecondRotated
      (profileLapse_pos scale) (profileLapse_monotone hscalePositive.le) q viscosity hqPositive.ne' hviscosity hsecondPartial]
    rw [coordinateViscousAxial_eq_profileMatrix (rotatedMetric rotation base) (rotatedScalar rotation height)
      (fun _ => prescribed y) transformed hsecondRotated scale viscosity hscalePositive hsecondHeight, hsecondPartial]
  have hfirstValue : prescribed x ≤ valueCap := by
    have h := hvalueBound x hxRegion
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (by dsimp only [valueCap]; linarith [le_abs_self valueBound]))
  have hsecondValue : prescribed y ≤ valueCap := by
    have h := hvalueBound y hyRegion
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (by dsimp only [valueCap]; linarith [le_abs_self valueBound]))
  have hfirstRadial : c ≤ (lower * profileMatrixAxial scale hscalePositive first (prescribed x) covector) * (1 + q) :=
    profile_axial_contact_lower scale lower upper valueCap (prescribed x) q hscale hlower hupper hvalueCap
      hfirstValue hqPositive.le first hfirstRotated.inv (fun vector => (hfirstMetric.2 vector).2)
  have hsecondRadial : c ≤ (lower * profileMatrixAxial scale hscalePositive second (prescribed y) covector) * (1 + q) :=
    profile_axial_contact_lower scale lower upper valueCap (prescribed y) q hscale hlower hupper hvalueCap
      hsecondValue hqPositive.le second hsecondRotated.inv (fun vector => (hsecondMetric.2 vector).2)
  let sourceFirst := AxialSchur.coordinateContraction (AxialSchur.modifiedMatrix first firstWeight)
    (fderiv ℝ (fderiv ℝ transformed) (rotation x))
  let sourceSecond := AxialSchur.coordinateContraction (AxialSchur.modifiedMatrix second secondWeight)
    (fderiv ℝ (fderiv ℝ transformed) (rotation y))
  rw [hfirstOperator] at hsourceFirst
  rw [hsecondOperator] at hsourceSecond
  have hvalueFirst : rotatedScalar rotation prescribed (rotation x) = prescribed x := by
    simp only [rotatedScalar, Function.comp_apply, rotation.symm_apply_apply]
  have hvalueSecond : rotatedScalar rotation prescribed (rotation y) = prescribed y := by
    simp only [rotatedScalar, Function.comp_apply, rotation.symm_apply_apply]
  have hfalse := hcontact viscosity hviscosity transformed psi (rotation x) (rotation y)
    (fun hequal => hne (rotation.injective hequal)) hfirstSmooth hsecondSmooth hrotatedCost hrotatedMaximum
    (by apply haligned.trans; ext i; fin_cases i <;> norm_num [axis,EuclideanSpace.single,PiLp.single_apply,Pi.single_apply])
    first second (rotatedScalar rotation prescribed (rotation x)) (rotatedScalar rotation prescribed (rotation y))
    hfirstMetric.1 hsecondMetric.1 (fun vector => (hfirstMetric.2 vector).1)
    (fun vector => (hfirstMetric.2 vector).2) (fun vector => (hsecondMetric.2 vector).1)
    (fun vector => (hsecondMetric.2 vector).2) c sourceConstant variation k delta sourceFirst sourceSecond
    hc hsourceConstant.le hvariation hk hdelta (by simpa only [hqEquals] using hq)
    (by simpa only [← rotation.map_sub, rotation.norm_map, ← dist_eq_norm] using hdistSmall.le)
    hlog hvariationAt
  have hnormRotation : ‖rotation x - rotation y‖ = ‖x - y‖ := by rw [← rotation.map_sub, rotation.norm_map]
  rw [hnormRotation, hqOriginal, hvalueFirst, hvalueSecond] at hfalse
  change c ≤ (lower * profileMatrixAxial scale hscalePositive first (prescribed x) covector) * (1 + q) →
      c ≤ (lower * profileMatrixAxial scale hscalePositive second (prescribed y) covector) * (1 + q) →
      AxialSchur.coordinateContraction (AxialSchur.modifiedMatrix first firstWeight)
        (fderiv ℝ (fderiv ℝ transformed) (rotation x)) = sourceFirst →
      AxialSchur.coordinateContraction (AxialSchur.modifiedMatrix second secondWeight)
        (fderiv ℝ (fderiv ℝ transformed) (rotation y)) = sourceSecond →
      |sourceFirst| ≤ sourceConstant * (1 + q) → |sourceSecond| ≤ sourceConstant * (1 + q) →
      variationConstant * variation ^ 2 * delta + 4 * sourceConstant < c * k → False at hfalse
  exact False.elim (hfalse hfirstRadial hsecondRadial rfl rfl
    hsourceFirst hsourceSecond hdominance)

theorem exists_coordinate_gradient_comparison_constants
    (base tensor : TensorField) (prescribed : SpatialPoint → ℝ)
    (region : Set SpatialPoint) (hcompact : IsCompact region) (hconvex : Convex ℝ region)
    (hnonempty : region.Nonempty)
    (hbase : ∀ point ∈ region, ContDiffAt ℝ 1 base point)
    (hprescribed : ∀ point ∈ region, ContDiffAt ℝ 1 prescribed point)
    (hpositive : ∀ point ∈ region, (base point).PosDef)
    (htensor : ContinuousOn tensor region) (scale loadBound : ℝ)
    (hscale : 4 ≤ scale) (hloadBound : 0 ≤ loadBound) :
    ∃ k delta : ℝ, 0 < k ∧ 0 < delta ∧ 2 * k * delta ≤ 1 ∧
      ∀ viscosity B : ℝ, 0 ≤ viscosity → 0 < B → 1 ≤ B * delta →
      ∀ height scalar load : SpatialPoint → ℝ,
      ContinuousOn scalar region →
      (∀ point ∈ interior region, ContDiffAt ℝ 2 scalar point) →
      (∀ point ∈ interior region,
        heightResidual (profileLapse scale) (WarpedGraph.gradientPairing base scalar scalar point)
          (height point) = prescribed point) →
      (∀ point ∈ interior region, |load point| ≤ loadBound) →
      (∀ point ∈ interior region,
        (∑ row : SpatialIndex, ∑ column : SpatialIndex,
          coordinateCoupledPrincipal base (profileLapse scale) height scalar point row column *
            (tensor point row column + coordinateFluxWeight base (profileLapse scale) height scalar point *
              coordinateHessian base scalar point row column)) + viscosity *
          (∑ row : SpatialIndex, ∑ column : SpatialIndex,
            (base point)⁻¹ row column * coordinateHessian base scalar point row column) = load point) →
      (∀ x ∈ region, ∀ y ∈ region, |scalar x - scalar y| ≤ Real.log (1 + B * delta) / k) →
      (∀ x ∈ region, ∀ y ∈ region, x ∉ interior region ∨ y ∉ interior region →
        scalar x - scalar y ≤ Real.log (1 + B * dist x y) / k) →
      LipschitzOnWith (Real.toNNReal (B / k)) scalar region := by
  obtain ⟨k,delta,hk,hdelta,hsmall,exclude⟩ := exists_coordinate_interior_contact_constants base tensor prescribed
    region hcompact hconvex hnonempty hbase hprescribed hpositive htensor scale loadBound hscale hloadBound
  refine ⟨k,delta,hk,hdelta,hsmall,?_⟩
  intro viscosity B hviscosity hB hlarge height scalar load hscalar hscalarC2 hheight hload hequation hheightBound hboundary
  rw [Real.toNNReal_of_nonneg (div_nonneg hB.le hk.le)]
  apply lipschitzOnWith_of_logarithmic_contacts hcompact hscalar hB hk hdelta
    (c := 1) (C := 0) (J := 0) zero_lt_one (by norm_num) (by norm_num) hlarge hsmall
    (by simpa only [zero_mul, mul_zero, zero_add, one_mul] using hk) hheightBound hboundary
  intro x hx y hy near cutoff positiveMax positiveValue
  exact (exclude viscosity B hviscosity hB hlarge height scalar load hscalar hscalarC2 hheight hload hequation
    x hx y hy near cutoff positiveMax positiveValue).elim

end

end JSPPenrose.CoupledWarp
