module

public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import JSPPenrose.ZeroDirichletC1TangentialHolder
public import JSPPenrose.C1JointFluxNormalRecovery

/-! C1 upper profile flux with Holder data gives C2 for the same retained weak solution. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp.ZeroDirichletProfileC1Witness

noncomputable section
set_option maxHeartbeats 1200000

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ContDiff Topology NNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open NeumannReflection NonlinearEvans VectorWeakChain ViscousJangReflection

variable {normal : SpatialIndex} {base : SpatialPoint} {outerRadius radius : ℝ}
  {scale : ℝ} {hscale : 0 < scale} {matrix : TensorField}
  {density prescribed : SpatialPoint → ℝ}
  {graph : H1amb (openUpperHalfBall normal base outerRadius)} {sourceBound slopeBound : ℝ}

theorem exists_C2_upper_of_C1_holder_fields
    (witness : ZeroDirichletProfileC1Witness normal base outerRadius radius scale hscale
      matrix density prescribed graph sourceBound slopeBound)
    (hbase : base normal = 0) (holderRadius : ℝ) (hholderRadius : 0 < holderRadius)
    (hholderSmall : holderRadius < radius / 8)
    (hpositive : ∀ point, 0 ≤ point normal → (matrix point).PosDef)
    (hflux : ∀ point ∈ ball base (radius / 8) ∩ closedUpperHalfSpace normal, ∀ slope : SpatialPoint,
      ContDiffWithinAt ℝ 1
        (fun pair : SpatialPoint × SpatialPoint => metricViscousProfileFlux scale hscale
          (fun other => positiveMatrixFrame (matrix other)) density prescribed 0 pair.1 pair.2)
        (closedUpperHalfSpace normal ×ˢ univ) (point, slope))
    (source : SpatialPoint → ℝ)
    (hsourceContinuous : ContinuousOn source
      (ball base (radius / 8) ∩ closedUpperHalfSpace normal))
    (hsource : (witness.upper_forcing : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall normal base (radius / 8))] source)
    (coefficientConstant sourceConstant exponent : ℝ≥0) (hexponent : 0 < exponent)
    (hprincipalHolder : HolderOnWith coefficientConstant exponent
      (reflectedCoefficient normal
        (upperJointFluxPrincipal normal
          (fun pair : SpatialPoint × SpatialPoint => metricViscousProfileFlux scale hscale
            (fun other => positiveMatrixFrame (matrix other)) density prescribed 0 pair.1 pair.2)
          witness.representative)) (closedBall base holderRadius))
    (hsourceHolder : ∀ direction, HolderOnWith sourceConstant exponent
      (fun point => upperJointFluxSpatial normal
        (fun pair : SpatialPoint × SpatialPoint => metricViscousProfileFlux scale hscale
          (fun other => positiveMatrixFrame (matrix other)) density prescribed 0 pair.1 pair.2)
        witness.representative direction point + source point • spatialDirection direction)
      (closedBall base holderRadius ∩ closedUpperHalfSpace normal)) :
    ∃ innerRadius > (0 : ℝ), innerRadius < holderRadius ∧
      ContDiffOn ℝ 2 witness.representative (closedBall base innerRadius ∩ closedUpperHalfSpace normal) := by
  let flux := fun pair : SpatialPoint × SpatialPoint => metricViscousProfileFlux scale hscale
    (fun other => positiveMatrixFrame (matrix other)) density prescribed 0 pair.1 pair.2
  let sourceValue := source
  let tangentRadius := holderRadius / 2
  have htangentRadius : 0 < tangentRadius := half_pos hholderRadius
  have htangentSmall : tangentRadius < radius / 8 :=
    (half_lt_self hholderRadius).trans hholderSmall
  have htangent := witness.tangential_C1_holder_of_C1_upper hbase holderRadius hholderRadius
    hholderSmall hpositive hflux source hsource coefficientConstant sourceConstant exponent
    hexponent hprincipalHolder hsourceHolder
  let region := ball base tangentRadius
  let upper := openUpperHalfBall normal base tangentRadius
  let half := closedUpperHalfSpace normal
  have hsmall : region ⊆ ball base (radius / 8) := ball_subset_ball htangentSmall.le
  have hupperSmall : upper ⊆ openUpperHalfBall normal base (radius / 8) :=
    inter_subset_inter_left _ hsmall
  have hregionOuter : region ⊆ ball base radius := ball_subset_ball (by linarith)
  have hC1 := witness.representative_C1.mono hsmall
  have hgradientContinuous : ContinuousOn (gradient witness.representative) region :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (hC1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have hsourceContinuousSmall : ContinuousOn sourceValue (region ∩ half) :=
    hsourceContinuous.mono (fun _ hp => ⟨hsmall hp.1, hp.2⟩)
  have hfluxAgrees (x : SpatialPoint) (hx : 0 ≤ x normal) (v : SpatialPoint) :
      dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 x v = flux (x,v) := by
    have hxM : reflectedMatrix normal matrix x = matrix x := by
      ext i j
      exact signedExtension_of_nonneg normal _ _ hx
    simp only [flux, dirichletReflectedProfileFlux, metricViscousProfileFlux, hxM, evenExtension,
      signedExtension_of_nonneg normal _ _ hx]
  let principal := fun row column point =>
    upperJointFluxPrincipal normal flux witness.representative point (spatialDirection column) row
  have hnormal (point : SpatialPoint) (hpoint : point ∈ region ∩ half) :
      0 < principal normal normal point := by
    have hupper : upperJointFluxPrincipal normal flux witness.representative point =
        witness.reflectedPrincipal point := by
      rw [upperJointFluxPrincipal_apply_eq_slope_derivative normal flux witness.representative hpoint.2
        (hflux point ⟨hsmall hpoint.1, hpoint.2⟩ _)]
      have hequal : dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point =
          (fun slope => flux (point, slope)) := by
        exact funext (hfluxAgrees point hpoint.2)
      rw [reflectedPrincipal, hequal]
    have hcoercive := witness.reflectedPrincipal_coercive (by linarith) (hsmall hpoint.1) (spatialDirection normal)
    have hentry : inner ℝ (witness.reflectedPrincipal point (spatialDirection normal))
        (spatialDirection normal) = principal normal normal point := by
      rw [← hupper]
      simp only [principal, spatialDirection, EuclideanSpace.inner_single_right, map_one, one_mul,
        conj_trivial]
    have hunit : ‖spatialDirection normal‖ = 1 := by simp [spatialDirection, PiLp.norm_single]
    rw [hunit, one_pow, mul_one, hentry] at hcoercive
    exact witness.monotonicity_pos.trans_le hcoercive
  obtain ⟨hessian, hweakHessian, hfirst, hsecond⟩ :=
    witness.exists_weak_hessian tangentRadius htangentRadius htangentSmall
  have hgradient : (fun point => vectorOfClasses (fun row => witness.extension row.succ) point)
      =ᵐ[volume.restrict region] gradient witness.representative := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsmall
      (ae_all_iff.mpr witness.representative_derivative),
      ae_restrict_of_ae_restrict_of_subset hregionOuter
        (vectorOfClasses_ae (fun row => witness.extension row.succ))]
      with point hderivative hvector
    rw [hvector]
    ext row
    exact (hderivative row).symm.trans
      (gradient_coordinate_apply witness.representative point row).symm
  have hsourceFull : (witness.forcing : SpatialPoint → ℝ) =ᵐ[volume.restrict upper] sourceValue :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset
      (inter_subset_inter_left _ hregionOuter) witness.forcing_upper)
      (ae_restrict_of_ae_restrict_of_subset hupperSmall hsource)
  have hweak (test : SpatialPoint → ℝ) (htest : IsTestFn upper test) :
      (∫ point in upper, inner ℝ (flux (point, gradient witness.representative point))
        (gradient test point)) = ∫ point in upper, sourceValue point * test point := by
    have horiginal := witness.weak_equation test (htest.mono (inter_subset_left.trans hregionOuter))
    have hzeroGradient (point : SpatialPoint) (hp : point ∉ upper) : gradient test point = 0 := by
      have hnot : point ∉ tsupport test := fun h => hp (htest.tsupport_subset h)
      simp only [gradient, fderiv_of_notMem_tsupport ℝ hnot, map_zero]
    have hzeroValue (point : SpatialPoint) (hp : point ∉ upper) : test point = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hp (htest.tsupport_subset h))
    have hleft :
        (∫ point in ball base radius, inner ℝ
          (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point
            (vectorOfClasses (fun row => witness.extension row.succ) point)) (gradient test point)) =
          ∫ point in upper, inner ℝ (flux (point, gradient witness.representative point))
            (gradient test point) := by
      have hrestricted :
          (∫ point in ball base radius, inner ℝ
            (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point
              (vectorOfClasses (fun row => witness.extension row.succ) point)) (gradient test point)) =
            ∫ point in upper, inner ℝ
              (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point
                (vectorOfClasses (fun row => witness.extension row.succ) point)) (gradient test point) := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun point hp => by rw [hzeroGradient point (fun hu => hp ((inter_subset_left.trans hregionOuter) hu)),
            inner_zero_right]), setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun point hp => by rw [hzeroGradient point hp, inner_zero_right])]
      rw [hrestricted]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hgradient,
        ae_restrict_mem (isOpen_openUpperHalfBall normal base tangentRadius).measurableSet]
        with point hg hp
      rw [hg]
      rw [hfluxAgrees point (show 0 < point normal from hp.2).le]
    have hright : (∫ point in ball base radius, witness.forcing point * test point) =
        ∫ point in upper, sourceValue point * test point := by
      have hrestricted : (∫ point in ball base radius, witness.forcing point * test point) =
          ∫ point in upper, witness.forcing point * test point := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun point hp => by rw [hzeroValue point (fun hu => hp ((inter_subset_left.trans hregionOuter) hu)), mul_zero]),
          setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun point hp => by rw [hzeroValue point hp, mul_zero])]
      rw [hrestricted]
      exact integral_congr_ae (hsourceFull.mono fun point hp => by dsimp only; rw [hp])
    exact hleft.symm.trans (horiginal.trans hright)
  have hgradientMem : MemLp (gradient witness.representative) 2 (volume.restrict region) := by
    apply MemLp.of_eval_piLp
    intro direction
    apply (hfirst direction).ae_eq
    exact Eventually.of_forall fun point => (gradient_coordinate_apply witness.representative point direction).symm
  have hfluxSmooth : ContDiffOn ℝ 1 flux (upper ×ˢ (univ : Set SpatialPoint)) := by
    intro pair hpair
    exact ((hflux pair.1 ⟨hsmall hpair.1.1, (show 0 < pair.1 normal from hpair.1.2).le⟩ pair.2).contDiffAt
      (prod_mem_nhds (closedUpperHalfSpace_mem_nhds normal hpair.1.2) univ_mem)).contDiffWithinAt
  have hfluxZero (point : SpatialPoint) :
      dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point 0 = 0 :=
    metricViscousProfileFlux_zero scale hscale _ _ _ 0 point
  have hfluxMem : MemLp (fun point => flux (point, gradient witness.representative point)) 2
      (volume.restrict upper) := by
    have hreflected : MemLp (fun point =>
        dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point
          (gradient witness.representative point)) 2 (volume.restrict region) := by
      apply hgradientMem.of_le_mul (c := witness.vectorLip)
      · exact (witness.flux_continuous.comp_continuousOn
          (continuousOn_id.prodMk hgradientContinuous)).aestronglyMeasurable isOpen_ball.measurableSet
      · exact Eventually.of_forall fun point => by
          simpa only [hfluxZero, sub_zero] using
            witness.flux_lipschitz point (gradient witness.representative point) 0
    apply (hreflected.mono_measure (Measure.restrict_mono_set volume (show upper ⊆ region from inter_subset_left))).ae_eq
    filter_upwards [ae_restrict_mem (isOpen_openUpperHalfBall normal base tangentRadius).measurableSet]
      with point hp
    exact hfluxAgrees point (show 0 < point normal from hp.2).le _
  have hprincipalBound (point : SpatialPoint) (hp : point ∈ upper) :
      ‖jointFluxPrincipal flux witness.representative point‖ ≤ witness.vectorLip := by
    have hderivative := ((hfluxSmooth.contDiffAt
      (((isOpen_openUpperHalfBall normal base tangentRadius).prod isOpen_univ).mem_nhds
        (show (point, gradient witness.representative point) ∈ upper ×ˢ univ from
          ⟨hp, mem_univ _⟩))).differentiableAt one_ne_zero).hasFDerivAt.comp
          (gradient witness.representative point)
            (hasFDerivAt_prodMk_right point (gradient witness.representative point))
    have hactual : jointFluxPrincipal flux witness.representative point =
        fderiv ℝ (fun slope => flux (point, slope)) (gradient witness.representative point) :=
      hderivative.fderiv.symm
    rw [hactual]
    apply norm_fderiv_le_of_lip' ℝ witness.vectorLip_nonneg
    exact Eventually.of_forall fun slope => by
      rw [← hfluxAgrees point (show 0 < point normal from hp.2).le,
        ← hfluxAgrees point (show 0 < point normal from hp.2).le]
      exact witness.flux_lipschitz point slope (gradient witness.representative point)
  have hspatial (first : SpatialPoint) (hf : first ∈ upper) (second : SpatialPoint) (hs : second ∈ upper)
      (slope : SpatialPoint) : ‖flux (first, slope) - flux (second, slope)‖ ≤
        witness.spatialLip * ‖first - second‖ * ‖slope‖ := by
    rw [← hfluxAgrees first (show 0 < first normal from hf.2).le,
      ← hfluxAgrees second (show 0 < second normal from hs.2).le]
    exact witness.flux_spatial first second slope
  have hspatialMem (direction : SpatialIndex) := joint_flux_spatial_memLp_of_C1
    (⟨upper, isOpen_openUpperHalfBall normal base tangentRadius⟩ : Opens SpatialPoint)
    witness.representative (hC1.mono inter_subset_left) flux hfluxSmooth
    witness.spatialLip witness.spatialLip_nonneg hspatial
    (hgradientMem.mono_measure (Measure.restrict_mono_set volume (show upper ⊆ region from inter_subset_left))) direction
  refine ⟨tangentRadius / 2, half_pos htangentRadius, ?_, ?_⟩
  · exact (half_lt_self htangentRadius).trans (half_lt_self hholderRadius)
  · exact contDiffOn_two_upper_of_C1_joint_flux normal base hbase tangentRadius htangentRadius
      (tangentRadius / 2) (half_pos htangentRadius) (half_lt_self htangentRadius)
      witness.representative hC1 hgradientMem hessian hweakHessian
      (fun direction hd => (htangent direction hd).1) flux
      (fun point hp slope => hflux point ⟨hsmall hp.1, hp.2⟩ slope)
      hfluxMem witness.vectorLip hprincipalBound hspatialMem sourceValue hsourceContinuousSmall hnormal hweak

end

end JSPPenrose.CoupledWarp.ZeroDirichletProfileC1Witness
