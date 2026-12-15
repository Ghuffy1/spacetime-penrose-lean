module

public import JSPPenrose.CompactNondivergenceCalculus
public import JSPPenrose.ClassicalEquationOfWeak

/-!
A classical constant-coefficient equation follows from its local weak
identity on an open set. The coefficient symmetry matches the order of
the two gradient indices in the weak bilinear form.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem matrix_entry_symmetry_of_operator_symmetry (matrix : CovariantTensor)
    (hsymmetric : (Elliptic.matrixCLM matrix : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (row column : SpatialIndex) : matrix row column = matrix column row := by
  have h := hsymmetric (spatialDirection column) (spatialDirection row)
  simpa [spatialDirection, Elliptic.matrixCLM_apply, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, PiLp.single_apply, Pi.single_apply] using h

theorem constant_principal_equation_of_localWeakSol
    {region : Set SpatialPoint} (hregion : IsOpen region)
    (matrix : CovariantTensor)
    (hsymmetric : (Elliptic.matrixCLM matrix : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (function source : SpatialPoint → ℝ)
    (hfunction : ContDiffOn ℝ 2 function region)
    (hsource : ContinuousOn source region)
    (hweak : LocalWeakSol region (fun _ => matrix) (fun _ _ => 0) (fun _ => 0)
      source function (fun index => partialD index function)) :
    ∀ point ∈ region, principalValue (fun _ => matrix) function point = source point := by
  let flux := coordinateFlux (fun _ => matrix) function
  let residual : SpatialPoint → ℝ := fun point => spatialDivergence flux point + source point
  have hfunctionAt (point : SpatialPoint) (hpoint : point ∈ region) :
      ContDiffAt ℝ 2 function point := hfunction.contDiffAt (hregion.mem_nhds hpoint)
  have hfluxAt (point : SpatialPoint) (hpoint : point ∈ region) :
      ContDiffAt ℝ 1 flux point :=
    coordinateFlux_contDiffAt_one contDiffAt_const (hfunctionAt point hpoint)
  have hfluxOn : ContDiffOn ℝ 1 flux region := fun point hpoint =>
    (hfluxAt point hpoint).contDiffWithinAt
  have hdivContinuous : ContinuousOn (spatialDivergence flux) region := by
    apply continuousOn_finsetSum
    intro index _
    exact (continuous_apply index).comp_continuousOn
      ((hfluxOn.continuousOn_fderiv_of_isOpen hregion le_rfl).clm_apply continuousOn_const)
  have hresidualContinuous : ContinuousOn residual region := hdivContinuous.add hsource
  have hpartialContinuous (index : SpatialIndex) : ContinuousOn (partialD index function) region :=
    (hfunction.continuousOn_fderiv_of_isOpen hregion (by norm_num)).clm_apply continuousOn_const
  have hresidualZero : ∀ test : SpatialPoint → ℝ, ContDiff ℝ ∞ test →
      HasCompactSupport test → tsupport test ⊆ region →
        (∫ point, test point • residual point) = 0 := by
    intro test htest hsupport hsubset
    have htestPartial (index : SpatialIndex) : Continuous (partialD index test) :=
      (htest.continuous_fderiv (by simp)).clm_apply continuous_const
    have htestZero (point : SpatialPoint) (hpoint : point ∉ tsupport test) : test point = 0 :=
      image_eq_zero_of_notMem_tsupport hpoint
    have htestPartialZero (index : SpatialIndex) (point : SpatialPoint)
        (hpoint : point ∉ tsupport test) : partialD index test point = 0 :=
      image_eq_zero_of_notMem_tsupport
        (fun h => hpoint (tsupport_partialD_subset index test h))
    have hterm (i j : SpatialIndex) : Integrable (fun point =>
        matrix i j * partialD i function point * partialD j test point) :=
      integrable_of_tsupport_subset_compact _ (tsupport test) hsupport
        ((continuousOn_const.mul ((hpartialContinuous i).mono hsubset)).mul
          (htestPartial j).continuousOn)
        (fun point hpoint => by
          by_contra houtside
          apply hpoint
          change matrix i j * partialD i function point * partialD j test point = 0
          rw [htestPartialZero j point houtside, mul_zero])
    have hsourceTerm : Integrable (fun point => source point * test point) :=
      integrable_of_tsupport_subset_compact _ (tsupport test) hsupport
        ((hsource.mono hsubset).mul htest.continuous.continuousOn)
        (fun point hpoint => by
          by_contra houtside
          apply hpoint
          change source point * test point = 0
          rw [htestZero point houtside, mul_zero])
    have hdivTerm : Integrable (fun point => test point * spatialDivergence flux point) :=
      integrable_of_tsupport_subset_compact _ (tsupport test) hsupport
        (htest.continuous.continuousOn.mul (hdivContinuous.mono hsubset))
        (fun point hpoint => by
          by_contra houtside
          apply hpoint
          change test point * spatialDivergence flux point = 0
          rw [htestZero point houtside, zero_mul])
    have hpairPoint (point : SpatialPoint) :
        (∑ i, ∑ j, matrix i j * partialD i function point * partialD j test point) =
        ∑ j, partialDerivative j test point * flux point j := by
      change (∑ i, ∑ j, matrix i j *
        partialDerivative i function point * partialDerivative j test point) = _
      simp only [flux, coordinateFlux, Finset.mul_sum, partialD_eq_partialDerivative]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [matrix_entry_symmetry_of_operator_symmetry matrix hsymmetric i j]
      ring
    have hpairTerm : Integrable (fun point => ∑ j, partialDerivative j test point * flux point j) := by
      apply (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j).congr
      exact Eventually.of_forall hpairPoint
    have htermRegion (i j : SpatialIndex) :
        (∫ point in region, matrix i j * partialD i function point * partialD j test point) =
        ∫ point, matrix i j * partialD i function point * partialD j test point :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun point hpoint => by
        change matrix i j * partialD i function point * partialD j test point = 0
        rw [htestPartialZero j point (fun h => hpoint (hsubset h)), mul_zero]
    have hsourceRegion : (∫ point in region, source point * test point) =
        ∫ point, source point * test point :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun point hpoint => by
        change source point * test point = 0
        rw [htestZero point (fun h => hpoint (hsubset h)), mul_zero]
    have hsumIntegral : (∫ point, ∑ i, ∑ j, matrix i j *
        partialD i function point * partialD j test point) =
        ∑ i, ∑ j, ∫ point, matrix i j * partialD i function point * partialD j test point := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hterm i j))]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum _ (fun j _ => hterm i j)
    have hweakTest := hweak test htest hsupport hsubset
    change (∑ i, ∑ j, ∫ point in region, matrix i j *
      partialD i function point * partialD j test point) +
      (∑ i, ∫ point in region, 0 * partialD i function point * test point) +
      (∫ point in region, 0 * function point * test point) =
      ∫ point in region, source point * test point at hweakTest
    simp only [zero_mul, integral_zero, Finset.sum_const_zero, add_zero] at hweakTest
    simp_rw [htermRegion] at hweakTest
    rw [hsourceRegion, ← hsumIntegral] at hweakTest
    have hpairIntegral : (∫ point, ∑ j, partialDerivative j test point * flux point j) =
        ∫ point, source point * test point :=
      (integral_congr_ae (Eventually.of_forall hpairPoint)).symm.trans hweakTest
    have hparts := integral_spatial_integrationByParts_of_support (htest.of_le (by simp))
      (fun point hpoint => hfluxAt point (hsubset hpoint)) hsupport
    rw [integral_add hpairTerm hdivTerm] at hparts
    have hresidualIntegral : (∫ point, test point • residual point) =
        (∫ point, test point * spatialDivergence flux point) +
        (∫ point, source point * test point) := by
      have hequal : (fun point => test point • residual point) =
          fun point => test point * spatialDivergence flux point + source point * test point := by
        funext point
        dsimp only [residual]
        simp only [smul_eq_mul]
        ring
      rw [hequal, integral_add hdivTerm hsourceTerm]
    rw [hresidualIntegral]
    linarith
  have hzero := hregion.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hresidualContinuous.locallyIntegrableOn hregion.measurableSet) hresidualZero
  have hzeroRestricted : residual =ᵐ[volume.restrict region] fun _ => 0 := by
    apply (ae_restrict_iff' hregion.measurableSet).mpr
    exact hzero
  have hzeroPointwise := MeasureTheory.Measure.eqOn_open_of_ae_eq hzeroRestricted hregion
    hresidualContinuous continuousOn_const
  intro point hpoint
  have hpointZero := hzeroPointwise hpoint
  change spatialDivergence (coordinateFlux (fun _ => matrix) function) point + source point = 0 at hpointZero
  rw [coordinateFlux_divergence contDiffAt_const (hfunctionAt point hpoint)] at hpointZero
  simp only [partialD, fderiv_const_apply, ContinuousLinearMap.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero] at hpointZero
  linarith

end

end JSPPenrose.CompactFlatHessian
