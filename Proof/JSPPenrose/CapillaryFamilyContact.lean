module
public import CoordinatePatchContact
public import JSPPenrose.CapillaryFamilyContactSource
public import JSPPenrose.CoupledCoordinateGradientBound
import all JSPPenrose.CoupledCoordinateGradientBound

/-! Common two-point contact constants use values and increments of the
prescribed field only at the two points of the putative contact. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.CoupledWarp
noncomputable section
open Filter Set Matrix
open scoped Topology ContDiff NNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EuclideanContactAlignment

theorem exists_family_coordinate_contact_threshold
    (base tensor : TensorField) (valueBound incrementBound : ℝ)
    (hvalueBound : 0 ≤ valueBound) (hincrementBound : 0 ≤ incrementBound)
    (region : Set SpatialPoint) (hcompact : IsCompact region) (hconvex : Convex ℝ region)
    (hnonempty : region.Nonempty)
    (hbase : ∀ point ∈ region, ContDiffAt ℝ 1 base point)
    (hpositive : ∀ point ∈ region, (base point).PosDef)
    (htensor : ContinuousOn tensor region) (scale loadBound : ℝ)
    (hscale : 4 ≤ scale) (hloadBound : 0 ≤ loadBound) :
    ∃ threshold > (0 : ℝ), ∀ k ≥ threshold, ∃ delta > (0 : ℝ), 2*k*delta ≤ 1 ∧
      ∀ viscosity B : ℝ, 0 ≤ viscosity → 0 < B → 1 ≤ B*delta →
      ∀ prescribed height scalar load : SpatialPoint → ℝ, ∀ x ∈ region, ∀ y ∈ region,
        |prescribed x| ≤ valueBound → |prescribed y| ≤ valueBound →
        |prescribed x - prescribed y| ≤ incrementBound * dist x y →
        CoordinateEquationAt base tensor prescribed scale viscosity loadBound height scalar load x →
        CoordinateEquationAt base tensor prescribed scale viscosity loadBound height scalar load y →
        0 < dist x y → dist x y < delta →
        IsLocalMax (fun pair : SpatialPoint × SpatialPoint => scalar pair.1-scalar pair.2-
          Real.log (1+B*dist pair.1 pair.2)/k) (x,y) → False := by
  have hscalePositive : 0 < scale := by linarith only [hscale]
  obtain ⟨lower, upper, metricVariation, connection, hlower, hupper, hmetricVariation, hconnection,
      hmetrics, metricEstimate, hconnectionBound⟩ := exists_compact_rotated_bounds base (fun _ => 0)
        region hcompact hconvex hnonempty hbase (fun _ _ => contDiffAt_const) hpositive
  let variation := metricVariation + incrementBound
  have hvariation : 0 ≤ variation := add_nonneg hmetricVariation hincrementBound
  have hinverse : ∀ (rotation : Rotation) point, point ∈ region → ∀ vector : CartesianPoint,
      vector ⬝ᵥ ((rotatedMetric rotation base (rotation point))⁻¹ *ᵥ vector) ≤ upper * (vector ⬝ᵥ vector) :=
    fun rotation point hpoint vector => ((hmetrics rotation point hpoint).2 vector).2
  obtain ⟨sourceConstant, hsourceConstant, hsource⟩ := exists_compact_family_normalized_source_bound
    base tensor valueBound hvalueBound region hcompact htensor scale upper connection loadBound
    hscalePositive hupper hconnection hloadBound hpositive hinverse hconnectionBound
  let valueCap := valueBound
  let axialLower : ℝ := 4 / ((4 + scale) * (1 + Real.exp (8 * valueCap)))
  let slopeFactor : ℝ := 1 + Real.sqrt upper
  let c : ℝ := lower * axialLower / slopeFactor
  have hvalueCap : 0 ≤ valueCap := hvalueBound
  have haxialLower : 0 < axialLower := by dsimp only [axialLower]; positivity
  have hslopeFactor : 0 < slopeFactor := by dsimp only [slopeFactor]; positivity
  have hc : 0 < c := div_pos (mul_pos hlower haxialLower) hslopeFactor
  obtain ⟨variationConstant, hvariationConstant, hcontact⟩ :=
    exists_viscous_aligned_contact_contradiction_constant scale hscalePositive lower upper hlower hupper.le
  let threshold : ℝ := (4 * sourceConstant + 1) / c
  have ht : 0 < threshold := by dsimp [threshold]; positivity
  refine ⟨threshold,ht,?_⟩
  intro k large
  have hk : 0 < k := ht.trans_le large
  let delta : ℝ := min (1 / (2 * k)) (1 / (2 * (variationConstant * variation ^ 2 + 1)))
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
    have hkIdentity : 4 * sourceConstant + 1 ≤ c * k := by
      have hh := mul_le_mul_of_nonneg_left large hc.le
      have eq : c * threshold = 4 * sourceConstant + 1 := by dsimp only [threshold]; field_simp [hc.ne']
      rwa [eq] at hh
    have hproduct : variationConstant * variation ^ 2 * delta ≤
        variationConstant * variation ^ 2 / (2 * (variationConstant * variation ^ 2 + 1)) := by
      simpa only [delta, mul_one_div] using h
    linarith only [hproduct, hratio, hkIdentity]
  refine ⟨delta,hdelta,hsmall,?_⟩
  intro viscosity B hviscosity hB hlarge prescribed height scalar load x hxRegion y hyRegion
    boundX boundY differenceBound sx sy hdist hdistSmall hmaximum
  obtain ⟨hcx,hhx,hlx,hex⟩ := sx
  obtain ⟨hcy,hhy,hly,hey⟩ := sy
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
    hcx hcy hcost' hmaximum'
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
      simpa only [rotation.symm_apply_apply] using hcx
    have h := hscalarAt.comp (rotation x) rotation.symm.toContinuousLinearEquiv.contDiff.contDiffAt
    simpa only [transformed, rotatedScalar, Function.comp_def, rotation.symm_apply_apply] using h
  have hsecondSmooth : ContDiffAt ℝ 2 transformed (rotation y) := by
    have hscalarAt : ContDiffAt ℝ 2 scalar (rotation.symm (rotation y)) := by
      simpa only [rotation.symm_apply_apply] using hcy
    have h := hscalarAt.comp (rotation y) rotation.symm.toContinuousLinearEquiv.contDiff.contDiffAt
    simpa only [transformed, rotatedScalar, Function.comp_def, rotation.symm_apply_apply] using h
  have hrotatedCost : ContDiffAt ℝ 2 psi ‖rotation x - rotation y‖ := by
    simpa only [← rotation.map_sub, rotation.norm_map] using hcost'
  have hlog : fderiv ℝ (fderiv ℝ psi) ‖rotation x - rotation y‖ 1 1 =
      -k * (deriv psi ‖rotation x - rotation y‖) ^ 2 := by
    rw [hqEquals, ← rotation.map_sub, rotation.norm_map]
    simpa only [psi, q, dist_eq_norm] using hcost.2.2
  have onlyMetric := metricEstimate rotation x hxRegion y hyRegion
  simp only [rotatedScalar, Function.comp_apply, sub_self, abs_zero, add_zero] at onlyMetric
  have hvariationAt :
      ‖(rotatedMetric rotation base (rotation x))⁻¹ - (rotatedMetric rotation base (rotation y))⁻¹‖ +
        |rotatedScalar rotation prescribed (rotation x) - rotatedScalar rotation prescribed (rotation y)| ≤
          variation * ‖rotation x - rotation y‖ := by
    simp only [rotatedScalar, Function.comp_apply, rotation.symm_apply_apply]
    rw [show variation = metricVariation + incrementBound from rfl, add_mul]
    apply add_le_add onlyMetric
    simpa only [← rotation.map_sub, rotation.norm_map, ← dist_eq_norm] using differenceBound
  have hfirstRotated := rotatedMetric_positive rotation base (point := rotation x)
    (by simpa only [rotation.symm_apply_apply] using hpositive x hxRegion)
  have hsecondRotated := rotatedMetric_positive rotation base (point := rotation y)
    (by simpa only [rotation.symm_apply_apply] using hpositive y hyRegion)
  have hfirstDifferentiable : DifferentiableAt ℝ scalar (rotation.symm (rotation x)) := by
    simpa only [rotation.symm_apply_apply] using hcx.differentiableAt (by norm_num)
  have hsecondDifferentiable : DifferentiableAt ℝ scalar (rotation.symm (rotation y)) := by
    simpa only [rotation.symm_apply_apply] using hcy.differentiableAt (by norm_num)
  have hsourceFirst := hsource (prescribed x) boundX viscosity hviscosity rotation x hxRegion height scalar hcx
    q hqPositive hfirstPartial hhx (load x) hlx hex
  have hsourceSecond := hsource (prescribed y) boundY viscosity hviscosity rotation y hyRegion height scalar hcy
    q hqPositive hsecondPartial hhy (load y) hly hey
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
    simpa only [rotatedScalar,Function.comp_apply,rotation.symm_apply_apply] using hhx
  have hsecondHeight : heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing (rotatedMetric rotation base) transformed transformed (rotation y))
        (rotatedScalar rotation height (rotation y)) = prescribed y := by
    dsimp only [transformed]
    rw [metricSlope_rotated rotation base scalar (point := rotation y)
      (by simpa only [rotation.symm_apply_apply] using hpositive y hyRegion) hsecondDifferentiable]
    simpa only [rotatedScalar,Function.comp_apply,rotation.symm_apply_apply] using hhy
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
  have hfirstValue : prescribed x ≤ valueCap := (le_abs_self _).trans boundX
  have hsecondValue : prescribed y ≤ valueCap := (le_abs_self _).trans boundY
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

end
end JSPPenrose.CoupledWarp
