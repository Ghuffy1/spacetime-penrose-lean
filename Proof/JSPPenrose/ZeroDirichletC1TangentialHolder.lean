module

public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import JSPPenrose.ZeroDirichletC1TangentialEquation
public import JSPPenrose.UpperJointFluxFields
public import JSPPenrose.ReflectedProfilePrincipalBounds
public import JSPPenrose.TangentLinearGraphHolder
public import JSPPenrose.DirichletReflectedVectorL2

/-! C1 upper flux and Holder principal/forcing give the retained tangential C1 derivatives. -/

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

theorem tangential_C1_holder_of_C1_upper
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
    ∀ direction, direction ≠ normal →
      ContDiffOn ℝ 1 (partialD direction witness.representative) (ball base (holderRadius / 2)) ∧
      ∃ neighborhood : Set SpatialPoint, IsOpen neighborhood ∧ base ∈ neighborhood ∧
        neighborhood ⊆ ball base (holderRadius / 2) ∧
        ∃ constant holderExponent : ℝ≥0, 0 < holderExponent ∧
          HolderOnWith constant holderExponent
            (gradient (partialD direction witness.representative)) neighborhood := by
  let flux := fun pair : SpatialPoint × SpatialPoint => metricViscousProfileFlux scale hscale
    (fun other => positiveMatrixFrame (matrix other)) density prescribed 0 pair.1 pair.2
  let principal := reflectedCoefficient normal (upperJointFluxPrincipal normal flux witness.representative)
  let upperSource (direction : SpatialIndex) (point : SpatialPoint) :=
    upperJointFluxSpatial normal flux witness.representative direction point +
      source point • spatialDirection direction
  let innerRadius := holderRadius / 2
  have hinner : 0 < innerRadius := half_pos hholderRadius
  have hinnerHolder : innerRadius < holderRadius := half_lt_self hholderRadius
  have hinnerSmall : innerRadius < radius / 8 := hinnerHolder.trans hholderSmall
  have hball : ball base innerRadius ⊆ closedBall base holderRadius :=
    (ball_subset_ball hinnerHolder.le).trans ball_subset_closedBall
  have hballC1 : ball base innerRadius ⊆ ball base (radius / 8) := ball_subset_ball hinnerSmall.le
  obtain ⟨hessian, hweakHessian, hfirst, _hsecond, _hscalarParity, hparity⟩ :=
    witness.exists_weak_hessian_with_parity hbase innerRadius hinner hinnerSmall
  have hgradient : MemLp (gradient witness.representative) 2
      (volume.restrict (ball base innerRadius)) := by
    apply MemLp.of_eval_piLp
    intro direction
    apply (hfirst direction).ae_eq
    exact Eventually.of_forall fun point => (gradient_coordinate_apply witness.representative point direction).symm
  have hprincipalContinuous : ContinuousOn principal (ball base innerRadius) :=
    (hprincipalHolder.continuousOn hexponent).mono hball
  have hprincipalEqual (point : SpatialPoint) (hpoint : point ∈ ball base innerRadius) :
      principal point = witness.reflectedPrincipal point := by
    have hupperEqual (other : SpatialPoint) (ho : other ∈ ball base (radius / 8))
        (hn : 0 ≤ other normal) : upperJointFluxPrincipal normal flux witness.representative other =
          metricProfileSlopeDerivative scale hscale (fun other => positiveMatrixFrame (matrix other))
            density prescribed 0 other (gradient witness.representative other) := by
      rw [upperJointFluxPrincipal_apply_eq_slope_derivative normal flux witness.representative hn
        (hflux other ⟨ho, hn⟩ _)]
      exact (hasFDerivAt_metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame (matrix other)) density prescribed 0 other _).fderiv
    by_cases hn : 0 ≤ point normal
    · have hactual : dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point =
          metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame (matrix other))
            density prescribed 0 point := by
        funext slope
        have hm : reflectedMatrix normal matrix point = matrix point := by
          ext i j
          exact signedExtension_of_nonneg normal _ _ hn
        simp only [dirichletReflectedProfileFlux, metricViscousProfileFlux, hm,
          evenExtension, signedExtension_of_nonneg normal _ _ hn]
      rw [show principal point = upperJointFluxPrincipal normal flux witness.representative point from
        by simp only [principal, reflectedCoefficient, if_pos hn],
        hupperEqual point (hballC1 hpoint) hn, reflectedPrincipal, hactual,
        (hasFDerivAt_metricViscousProfileFlux scale hscale _ _ _ 0 point _).fderiv]
    · have hnegative := lt_of_not_ge hn
      have hr : reflection normal point ∈ ball base (radius / 8) := by
        simpa only [mem_ball, reflection_dist_center normal base hbase] using hballC1 hpoint
      have hrn : 0 ≤ (reflection normal point) normal := by
        rw [reflection_apply_normal]
        exact (neg_pos.mpr hnegative).le
      rw [show principal point = conjugateCoefficient normal
        (upperJointFluxPrincipal normal flux witness.representative (reflection normal point)) from
          by simp only [principal, reflectedCoefficient, if_neg hn],
        hupperEqual _ hr hrn, reflectedPrincipal,
        dirichlet_reflected_profile_slope_derivative normal scale hscale matrix density prescribed 0
          witness.representative hnegative (hpositive _ hrn)
          (witness.gradient_reflection hbase (hballC1 hpoint))]
  have hprincipalBound (point : SpatialPoint) (hpoint : point ∈ ball base innerRadius) :
      ‖principal point‖ ≤ witness.vectorLip := by
    rw [hprincipalEqual point hpoint]
    exact witness.reflectedPrincipal_norm_le point
  have hfluxSmooth : ContDiffOn ℝ 1 flux
      (openUpperHalfBall normal base innerRadius ×ˢ (univ : Set SpatialPoint)) := by
    intro pair hpair
    have hwithin := hflux pair.1 ⟨hballC1 hpair.1.1, (show 0 < pair.1 normal from hpair.1.2).le⟩ pair.2
    exact (hwithin.contDiffAt
      (prod_mem_nhds (closedUpperHalfSpace_mem_nhds normal hpair.1.2) univ_mem)).contDiffWithinAt
  have hmeasure : MeasurePreserving (reflection normal) (volume.restrict (ball base innerRadius))
      (volume.restrict (ball base innerRadius)) := by
    have hpreimage : reflection normal ⁻¹' ball base innerRadius = ball base innerRadius := by
      ext point
      simp only [mem_preimage, mem_ball, reflection_dist_center normal base hbase]
    have h := (reflection normal).measurePreserving.restrict_preimage
      (s := ball base innerRadius) isOpen_ball.measurableSet
    rwa [hpreimage] at h
  have hsourceGlobal := (ae_restrict_iff'
    (isOpen_openUpperHalfBall normal base (radius / 8)).measurableSet).mp hsource
  have hnonzero : ∀ᵐ point : SpatialPoint ∂volume, point normal ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using volume_interface normal
  intro direction hdirection
  have hsourceMem : MemLp (upperSource direction) 2
      (volume.restrict (openUpperHalfBall normal base innerRadius)) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact
      (isOpen_openUpperHalfBall normal base innerRadius).measurableSet
      ((isCompact_closedBall base holderRadius).inter_right
        (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) normal).continuous))
      (fun point hpoint => ⟨hball hpoint.1, (show 0 < point normal from hpoint.2).le⟩)
      ((hsourceHolder direction).continuousOn hexponent) 2
  have hsourceFull := CompactFlatHessian.dirichletReflectedVector_memLp normal base hbase innerRadius
    (upperSource direction) hsourceMem
  have hfluxL2 := CompactFlatHessian.linear_reflected_flux_memLp normal base hbase innerRadius
    principal hprincipalContinuous witness.vectorLip hprincipalBound
    (hessian direction) (upperSource direction) hsourceMem
  have hraw := witness.tangential_linear_equation_of_C1 hbase innerRadius hinner hinnerSmall
    (fun point hpoint => hpositive point (show 0 < point normal from hpoint.2).le) direction hdirection hessian hweakHessian (hparity direction hdirection)
    hgradient hfluxSmooth
  have hreflectedSource :
      CompactFlatHessian.dirichletReflectedVector normal
        (fun point => jointFluxSpatial flux witness.representative direction point +
          witness.upper_forcing point • spatialDirection direction)
      =ᵐ[volume.restrict (ball base innerRadius)]
        CompactFlatHessian.dirichletReflectedVector normal (upperSource direction) := by
    filter_upwards [ae_restrict_of_ae hsourceGlobal,
      hmeasure.quasiMeasurePreserving.ae (ae_restrict_of_ae hsourceGlobal),
      ae_restrict_of_ae hnonzero, ae_restrict_mem isOpen_ball.measurableSet]
      with point hsourcePoint hsourceReflected hpointNonzero hpoint
    by_cases hnonnegative : 0 ≤ point normal
    · have hp : point ∈ openUpperHalfBall normal base (radius / 8) :=
        ⟨hballC1 hpoint, lt_of_le_of_ne hnonnegative (Ne.symm hpointNonzero)⟩
      ext row
      simp only [CompactFlatHessian.dirichletReflectedVector, PiLp.toLp_apply,
        signedExtension_of_nonneg normal _ _ hnonnegative, upperSource]
      rw [upperJointFluxSpatial_eq normal flux witness.representative hp.2 direction,
        hsourcePoint hp]
    · have hnegative : point normal < 0 := lt_of_not_ge hnonnegative
      have hp : reflection normal point ∈ openUpperHalfBall normal base (radius / 8) := by
        refine ⟨?_, ?_⟩
        · simpa only [mem_ball, reflection_dist_center normal base hbase] using hballC1 hpoint
        · change 0 < (reflection normal point) normal
          rw [reflection_apply_normal]
          exact neg_pos.mpr hnegative
      ext row
      simp only [CompactFlatHessian.dirichletReflectedVector, PiLp.toLp_apply,
        signedExtension_of_neg normal _ _ hnegative, upperSource]
      rw [upperJointFluxSpatial_eq normal flux witness.representative hp.2 direction,
        hsourceReflected hp]
  have hweak (test : SpatialPoint → ℝ) (htest : IsTestFn (ball base innerRadius) test) :
      (∫ point in ball base innerRadius, inner ℝ
        (principal point (vectorOfClasses (hessian direction) point) +
          CompactFlatHessian.dirichletReflectedVector normal (upperSource direction) point)
        (gradient test point)) = 0 := by
    calc
      _ = ∫ point in ball base innerRadius, inner ℝ
          ((if 0 ≤ point normal then jointFluxPrincipal flux witness.representative point
              (WithLp.toLp 2 (fun row => hessian direction row point)) else
            -reflection normal (jointFluxPrincipal flux witness.representative (reflection normal point)
              (-reflection normal (WithLp.toLp 2 (fun row => hessian direction row point))))) +
            CompactFlatHessian.dirichletReflectedVector normal
              (fun other => jointFluxSpatial flux witness.representative direction other +
                witness.upper_forcing other • spatialDirection direction) point)
          (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [vectorOfClasses_ae (hessian direction), hreflectedSource,
          ae_restrict_of_ae hnonzero] with point hvector hsourceAt hpointNonzero
        rw [hvector, hsourceAt]
        by_cases hnonnegative : 0 ≤ point normal
        · have hp : 0 < point normal := lt_of_le_of_ne hnonnegative (Ne.symm hpointNonzero)
          simp only [principal, reflectedCoefficient, if_pos hnonnegative,
            upperJointFluxPrincipal_eq normal flux witness.representative hp]
        · have hnegative : point normal < 0 := lt_of_not_ge hnonnegative
          have hp : 0 < (reflection normal point) normal := by
            rw [reflection_apply_normal]
            exact neg_pos.mpr hnegative
          simp only [principal, reflectedCoefficient, if_neg hnonnegative,
            upperJointFluxPrincipal_eq normal flux witness.representative hp,
            conjugateCoefficient_apply, map_neg, neg_neg]
      _ = 0 := hraw test htest
  have hpartialContinuous : ContinuousOn (partialD direction witness.representative)
      (ball base innerRadius) :=
    ((witness.representative_C1.mono hballC1).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply
      continuousOn_const
  exact continuous_weak_tangent_C1_holder_of_reflected_equation normal base hbase innerRadius hinner
    (partialD direction witness.representative) hpartialContinuous (hfirst direction)
    (hessian direction) (hweakHessian direction) principal (upperSource direction) hfluxL2 hsourceFull hweak
    (fun point hpoint => by rw [hprincipalEqual point hpoint]; exact witness.reflectedPrincipal_symmetric point)
    (fun point hpoint => ⟨witness.monotonicity, witness.monotonicity_pos,
      by rw [hprincipalEqual point hpoint]; exact witness.reflectedPrincipal_coercive (by linarith) (hballC1 hpoint)⟩)
    coefficientConstant sourceConstant exponent hexponent (hprincipalHolder.mono hball)
    ((hsourceHolder direction).mono (fun point hpoint => ⟨hball hpoint.1, hpoint.2⟩))


end

end JSPPenrose.CoupledWarp.ZeroDirichletProfileC1Witness
