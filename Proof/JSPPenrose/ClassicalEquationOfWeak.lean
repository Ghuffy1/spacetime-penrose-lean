module

public import JSPPenrose.ScalarInteriorH2
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
A C2 interior weak solution of the density-weighted coordinate equation
satisfies the actual coordinate Laplacian equation pointwise. All compact
test integrals have explicit integrability proofs.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise

open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem coordinate_equation_of_localWeakSol
    {region : Set SpatialPoint} (hregion : IsOpen region)
    (metric : TensorField) (function source : SpatialPoint → ℝ)
    (hmetric : ContDiffOn ℝ ∞ metric region)
    (hsymmetric : ∀ point i j, metric point i j = metric point j i)
    (hdet : ∀ point ∈ region, 0 < (metric point).det)
    (hfunction : ContDiffOn ℝ 2 function region)
    (hsource : ContinuousOn source region)
    (hweak : LocalWeakSol region (weightedInverseMetric metric)
      (fun _ _ => 0) (fun _ => 0)
      (fun point => Real.sqrt (metric point).det * source point)
      function (fun index => partialD index function)) :
    ∀ point ∈ region, -coordinateLaplacian metric function point = source point := by
  let flux := laplacianFluxVector metric function
  let densitySource : SpatialPoint → ℝ := fun point =>
    Real.sqrt (metric point).det * source point
  let residual : SpatialPoint → ℝ := fun point =>
    spatialDivergence flux point + densitySource point
  have hmetricAt (point : SpatialPoint) (hpoint : point ∈ region) :
      ContDiffAt ℝ ∞ metric point := hmetric.contDiffAt (hregion.mem_nhds hpoint)
  have hfunctionAt (point : SpatialPoint) (hpoint : point ∈ region) :
      ContDiffAt ℝ 2 function point := hfunction.contDiffAt (hregion.mem_nhds hpoint)
  have hfluxAt (point : SpatialPoint) (hpoint : point ∈ region) :
      ContDiffAt ℝ 1 flux point :=
    laplacianFluxVector_contDiffAt_one (hmetricAt point hpoint) (hfunctionAt point hpoint)
      (hdet point hpoint)
  have hfluxOn : ContDiffOn ℝ 1 flux region := fun point hpoint =>
    (hfluxAt point hpoint).contDiffWithinAt
  have hdivContinuous : ContinuousOn (spatialDivergence flux) region := by
    apply continuousOn_finsetSum
    intro index _
    exact (continuous_apply index).comp_continuousOn
      ((hfluxOn.continuousOn_fderiv_of_isOpen hregion le_rfl).clm_apply continuousOn_const)
  have hdensityContinuous : ContinuousOn (fun point => Real.sqrt (metric point).det) region := by
    intro point hpoint
    have hentry (i j : SpatialIndex) : ContDiffAt ℝ ∞ (fun other => metric other i j) point :=
      (tensorEntryMap i j).contDiff.contDiffAt.comp point (hmetricAt point hpoint)
    exact ((contDiffAt_tensor_det hentry).sqrt (hdet point hpoint).ne').continuousAt.continuousWithinAt
  have hsourceContinuous : ContinuousOn densitySource region := hdensityContinuous.mul hsource
  have hresidualContinuous : ContinuousOn residual region := hdivContinuous.add hsourceContinuous
  have hweightedContinuous : ContinuousOn (weightedInverseMetric metric) region :=
    fun point hpoint => (weightedInverseMetric_contDiffAt (hmetricAt point hpoint)
      (hdet point hpoint)).continuousAt.continuousWithinAt
  have hpartialContinuous (index : SpatialIndex) : ContinuousOn (partialD index function) region :=
    (hfunction.continuousOn_fderiv_of_isOpen hregion (by norm_num)).clm_apply continuousOn_const
  have hweightedSymmetric (point : SpatialPoint) (i j : SpatialIndex) :
      weightedInverseMetric metric point i j = weightedInverseMetric metric point j i := by
    have hsymm : (metric point).IsSymm := by
      ext i j
      exact hsymmetric point j i
    have hinverse := congrArg (fun matrix : CovariantTensor => matrix j i) hsymm.inv
    simpa only [weightedInverseMetric, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply] using
      congrArg (fun value : ℝ => Real.sqrt (metric point).det * value) hinverse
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
        weightedInverseMetric metric point i j * partialD i function point * partialD j test point) :=
      integrable_of_tsupport_subset_compact _ (tsupport test) hsupport
        (((((tensorEntryMap i j).continuous.comp_continuousOn hweightedContinuous).mul
          (hpartialContinuous i)).mono hsubset).mul (htestPartial j).continuousOn)
        (fun point hpoint => by
          by_contra houtside
          apply hpoint
          change weightedInverseMetric metric point i j * partialD i function point * partialD j test point = 0
          rw [htestPartialZero j point houtside, mul_zero])
    have hsourceTerm : Integrable (fun point => densitySource point * test point) :=
      integrable_of_tsupport_subset_compact _ (tsupport test) hsupport
        ((hsourceContinuous.mono hsubset).mul htest.continuous.continuousOn)
        (fun point hpoint => by
          by_contra houtside
          apply hpoint
          change densitySource point * test point = 0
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
        (∑ i, ∑ j, weightedInverseMetric metric point i j *
          partialD i function point * partialD j test point) =
        ∑ j, partialDerivative j test point * flux point j := by
      change (∑ i, ∑ j, weightedInverseMetric metric point i j *
        partialDerivative i function point * partialDerivative j test point) = _
      simp only [flux, laplacianFluxVector, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [hweightedSymmetric point i j]
      ring
    have hpairTerm : Integrable (fun point => ∑ j, partialDerivative j test point * flux point j) := by
      apply (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j).congr
      exact Eventually.of_forall hpairPoint
    have htermRegion (i j : SpatialIndex) :
        (∫ point in region, weightedInverseMetric metric point i j *
          partialD i function point * partialD j test point) =
        ∫ point, weightedInverseMetric metric point i j *
          partialD i function point * partialD j test point :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun point hpoint => by
        rw [htestPartialZero j point (fun h => hpoint (hsubset h)), mul_zero]
    have hsourceRegion : (∫ point in region, densitySource point * test point) =
        ∫ point, densitySource point * test point :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun point hpoint => by
        rw [htestZero point (fun h => hpoint (hsubset h)), mul_zero]
    have hsumIntegral : (∫ point, ∑ i, ∑ j, weightedInverseMetric metric point i j *
        partialD i function point * partialD j test point) =
        ∑ i, ∑ j, ∫ point, weightedInverseMetric metric point i j *
          partialD i function point * partialD j test point := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hterm i j))]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum _ (fun j _ => hterm i j)
    have hweakTest := hweak test htest hsupport hsubset
    change (∑ i, ∑ j, ∫ point in region, weightedInverseMetric metric point i j *
      partialD i function point * partialD j test point) +
      (∑ i, ∫ point in region, 0 * partialD i function point * test point) +
      (∫ point in region, 0 * function point * test point) =
      ∫ point in region, densitySource point * test point at hweakTest
    simp only [zero_mul, integral_zero, Finset.sum_const_zero, add_zero] at hweakTest
    simp_rw [htermRegion] at hweakTest
    rw [hsourceRegion, ← hsumIntegral] at hweakTest
    have hpairIntegral : (∫ point, ∑ j, partialDerivative j test point * flux point j) =
        ∫ point, densitySource point * test point :=
      (integral_congr_ae (Eventually.of_forall hpairPoint)).symm.trans hweakTest
    have hparts := integral_spatial_integrationByParts_of_support (htest.of_le (by simp))
      (fun point hpoint => hfluxAt point (hsubset hpoint)) hsupport
    rw [integral_add hpairTerm hdivTerm] at hparts
    have hresidualIntegral : (∫ point, test point • residual point) =
        (∫ point, test point * spatialDivergence flux point) +
        (∫ point, densitySource point * test point) := by
      have hequal : (fun point => test point • residual point) =
          fun point => test point * spatialDivergence flux point + densitySource point * test point := by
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
  change spatialDivergence flux point + densitySource point = 0 at hpointZero
  rw [show spatialDivergence flux point =
      Real.sqrt (metric point).det * coordinateLaplacian metric function point from
    spatialDivergence_laplacianFlux_two (hmetricAt point hpoint) (hfunctionAt point hpoint)
      (hdet point hpoint) hsymmetric] at hpointZero
  change Real.sqrt (metric point).det * coordinateLaplacian metric function point +
    Real.sqrt (metric point).det * source point = 0 at hpointZero
  have hproduct : Real.sqrt (metric point).det *
      (coordinateLaplacian metric function point + source point) = 0 := by
    rwa [mul_add]
  have hsum := (mul_eq_zero.mp hproduct).resolve_left (Real.sqrt_pos.mpr (hdet point hpoint)).ne'
  linarith

end

end JSPPenrose
