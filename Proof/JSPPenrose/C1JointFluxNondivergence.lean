module

public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import JSPPenrose.LocalC1JointFluxWeakDerivative
public import JSPPenrose.UpperJointFluxFields

/-! The original weak joint-flux equation gives its nondivergence identity
for a C1 representative with an L2 weak Hessian. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.VectorWeakChain

noncomputable section
set_option maxHeartbeats 1200000

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ContDiff Topology RealInnerProductSpace
open EllipticPdes EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NonlinearEvans JSPPenrose.NeumannReflection

theorem joint_flux_nondivergence_of_C1
    (region : Opens SpatialPoint) (scalar : SpatialPoint → ℝ)
    (hscalar : ContDiffOn ℝ 1 scalar region)
    (hessian : SpatialIndex → SpatialIndex → L2D (region : Set SpatialPoint))
    (hweakHessian : ∀ direction, HasWeakGradOn (region : Set SpatialPoint)
      (partialD direction scalar) (fun index => hessian direction index))
    (flux : SpatialPoint × SpatialPoint → SpatialPoint)
    (hflux : ContDiffOn ℝ 1 flux (region ×ˢ (univ : Set SpatialPoint)))
    (hfluxMem : MemLp (fun point => flux (point, gradient scalar point)) 2 (volume.restrict region))
    (principalBound : ℝ)
    (hprincipalBound : ∀ point ∈ region, ‖jointFluxPrincipal flux scalar point‖ ≤ principalBound)
    (hspatialMem : ∀ direction, MemLp (jointFluxSpatial flux scalar direction) 2 (volume.restrict region))
    (source : SpatialPoint → ℝ) (hsource : LocallyIntegrableOn source region volume)
    (hweak : ∀ test : SpatialPoint → ℝ, IsTestFn region test →
      (∫ point in region, inner ℝ (flux (point, gradient scalar point)) (gradient test point)) =
        ∫ point in region, source point * test point) :
    ∀ᵐ point ∂volume.restrict region,
      (∑ row, ∑ column,
        (jointFluxPrincipal flux scalar point (spatialDirection column)) row *
          hessian column row point) =
        -source point - ∑ row, jointFluxSpatial flux scalar row point row := by
  have hexists (direction : SpatialIndex) := local_joint_flux_weak_derivative_L2
    region scalar hscalar hessian hweakHessian flux hflux hfluxMem direction
    principalBound hprincipalBound (hspatialMem direction)
  choose values derivative hvalues hderivative hformula using hexists
  let divergence : SpatialPoint → ℝ := fun point => ∑ row, derivative row row point
  have hdivergenceLocal : LocallyIntegrableOn divergence region volume := by
    apply locallyIntegrableOn_of_locallyIntegrable_restrict
    have h := locallyIntegrable_finsetSum Finset.univ
      (fun row _ => (Lp.memLp (derivative row row)).locallyIntegrable (by norm_num))
    simpa only [divergence] using h
  have hnegativeSource : LocallyIntegrableOn (fun point => -source point) region volume := hsource.neg
  have hdivergence : divergence =ᵐ[volume.restrict region] (fun point => -source point) := by
    apply ae_eq_of_forall_integral_smul_eq hdivergenceLocal hnegativeSource
    intro test htest hcompact hsupport
    let testData : IsTestFn region test := ⟨htest, hcompact, hsupport⟩
    have hparts (row : SpatialIndex) :
        (∫ point in region, flux (point, gradient scalar point) row * partialD row test point) =
          -(∫ point in region, derivative row row point * test point) := by
      have h := hderivative row row test htest hcompact hsupport
      have hleft : (∫ point in region, values row row point * partialD row test point) =
          ∫ point in region, flux (point, gradient scalar point) row * partialD row test point :=
        integral_congr_ae ((hvalues row row).mono fun point hp => by dsimp only; rw [hp])
      rwa [hleft] at h
    have hleftTerms (row : SpatialIndex) : IntegrableOn
        (fun point => flux (point, gradient scalar point) row * partialD row test point) region volume :=
      (hfluxMem.eval_piLp row).integrable_mul (testData.memLp_partialD row)
    have hrightTerms (row : SpatialIndex) : IntegrableOn
        (fun point => derivative row row point * test point) region volume :=
      (Lp.memLp (derivative row row)).integrable_mul testData.memLp
    have hsum : (∫ point in region, source point * test point) =
        -(∫ point in region, divergence point * test point) := by
      calc
        _ = ∫ point in region, inner ℝ (flux (point, gradient scalar point)) (gradient test point) :=
          (hweak test testData).symm
        _ = ∫ point in region, ∑ row, flux (point, gradient scalar point) row *
            partialD row test point := by
          apply integral_congr_ae
          exact Eventually.of_forall fun point => by
            simp only [PiLp.inner_apply, Real.inner_apply, gradient_coordinate_apply]
            rfl
        _ = ∑ row, ∫ point in region, flux (point, gradient scalar point) row * partialD row test point :=
          integral_finsetSum _ (fun row _ => hleftTerms row)
        _ = -(∑ row, ∫ point in region, derivative row row point * test point) := by
          simp only [hparts, Finset.sum_neg_distrib]
        _ = _ := by
          rw [← integral_finsetSum _ (fun row _ => hrightTerms row)]
          simp only [divergence, Finset.sum_mul]
    have hzeroLeft (point : SpatialPoint) (hp : point ∉ region) : test point = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm => hp (hsupport hm))
    have htestDivergence : (∫ point, test point * divergence point) =
        ∫ point in region, divergence point * test point := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun point hp => by rw [hzeroLeft point hp, zero_mul])]
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => mul_comm _ _
    have htestSource : (∫ point, test point * -source point) =
        -(∫ point in region, source point * test point) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun point hp => by rw [hzeroLeft point hp, zero_mul])]
      rw [← integral_neg]
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => by ring
    simp only [smul_eq_mul]
    rw [htestDivergence, htestSource, hsum, neg_neg]
  have hpartialContinuous (row : SpatialIndex) : ContinuousOn (partialD row scalar) region :=
    (hscalar.continuousOn_fderiv_of_isOpen region.isOpen le_rfl).clm_apply continuousOn_const
  have hfirstFrechet : HasWeakFDerivOn region scalar
      (gradCLM (fun row => partialD row scalar)) volume :=
    (hasWeakGradOn_iff_hasWeakFDerivOn region.isOpen
      (hscalar.continuousOn.locallyIntegrableOn region.isOpen.measurableSet)
      (fun row => (hpartialContinuous row).locallyIntegrableOn region.isOpen.measurableSet)).mp
        (hasWeakGradOn_of_coordinate_contDiffOn region.isOpen hscalar)
  have hsecondFrechet (row : SpatialIndex) : HasWeakFDerivOn region (partialD row scalar)
      (gradCLM (fun column => hessian row column)) volume :=
    (hasWeakGradOn_iff_hasWeakFDerivOn region.isOpen
      ((hpartialContinuous row).locallyIntegrableOn region.isOpen.measurableSet)
      (fun column => locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp (hessian row column)).locallyIntegrable (by norm_num)))).mp (hweakHessian row)
  have hsymmetry (row column : SpatialIndex) :
      (hessian row column : SpatialPoint → ℝ) =ᵐ[volume.restrict region] hessian column row := by
    simpa only [gradCLM_apply_single] using weak_hessian_symmetry region scalar
      (fun row => partialD row scalar) (fun row => gradCLM (fun column => hessian row column))
      hfirstFrechet hsecondFrechet row column
  filter_upwards [hdivergence, ae_all_iff.mpr hformula,
    ae_all_iff.mpr (fun direction => vectorOfClasses_ae (derivative direction)),
    ae_all_iff.mpr (fun direction => vectorOfClasses_ae (fun column => hessian direction column)),
    ae_all_iff.mpr (fun row => ae_all_iff.mpr (hsymmetry row))]
      with point hd hf hder hhes hs
  have hentry (row : SpatialIndex) : derivative row row point =
      (∑ column, (jointFluxPrincipal flux scalar point (spatialDirection column)) row *
        hessian row column point) + jointFluxSpatial flux scalar row point row := by
    have heq := congrArg (fun vector : SpatialPoint => vector row) (hf row)
    rw [hder row, hhes row] at heq
    simp only [PiLp.toLp_apply, PiLp.add_apply] at heq
    rw [heq]
    congr 1
    have hexpand : (WithLp.toLp 2 (fun column => hessian row column point) : SpatialPoint) =
        ∑ column, (hessian row column point) • spatialDirection column := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, spatialDirection]
        using ((EuclideanSpace.basisFun SpatialIndex ℝ).sum_repr
          (WithLp.toLp 2 (fun column => hessian row column point))).symm
    change ((EuclideanSpace.proj row).comp (jointFluxPrincipal flux scalar point))
      (WithLp.toLp 2 (fun column => hessian row column point)) = _
    rw [hexpand, map_sum]
    apply Finset.sum_congr rfl
    intro column _
    simp only [map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply]
    exact mul_comm _ _
  change (∑ row, derivative row row point) = -source point at hd
  simp_rw [hentry] at hd
  rw [Finset.sum_add_distrib] at hd
  calc
    _ = ∑ row, ∑ column,
        (jointFluxPrincipal flux scalar point (spatialDirection column)) row *
          hessian row column point := by
      apply Finset.sum_congr rfl
      intro row _
      apply Finset.sum_congr rfl
      intro column _
      rw [hs row column]
    _ = _ := eq_sub_iff_add_eq.mpr hd

end

end JSPPenrose.VectorWeakChain
