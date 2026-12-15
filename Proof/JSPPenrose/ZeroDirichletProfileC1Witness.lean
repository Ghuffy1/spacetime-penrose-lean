module

public import JSPPenrose.ZeroDirichletProfileWeakData

/-! The same bounded-gradient odd weak graph has a retained C1 representative. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff ENNReal NNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open NeumannReflection ManifoldMixedGraph.ArtificialDirichlet NonlinearEvans

structure ZeroDirichletProfileC1Witness
    (normal : SpatialIndex) (base : SpatialPoint) (outerRadius radius : ℝ)
    (scale : ℝ) (hscale : 0 < scale) (matrix : TensorField)
    (density prescribed : SpatialPoint → ℝ)
    (graph : H1amb (ball base outerRadius ∩ upperHalfSpace normal)) (sourceBound slopeBound : ℝ)
    extends ZeroDirichletProfileWeakData normal base outerRadius radius scale hscale
      matrix density prescribed graph sourceBound slopeBound where
  representative : SpatialPoint → ℝ
  representative_C1 : ContDiffOn ℝ 1 representative (ball base (radius / 8))
  representative_value : representative =ᵐ[volume.restrict (ball base (radius / 8))] extension 0
  representative_derivative : ∀ direction, (fun point => partialD direction representative point)
    =ᵐ[volume.restrict (ball base (radius / 8))] extension direction.succ
  representative_upper_value : representative
    =ᵐ[volume.restrict (ball base (radius / 8) ∩ upperHalfSpace normal)] graph 0
  representative_upper_derivative : ∀ direction, (fun point => partialD direction representative point)
    =ᵐ[volume.restrict (ball base (radius / 8) ∩ upperHalfSpace normal)] graph direction.succ
  representative_gradient_bound : ∀ point ∈ ball base (radius / 8), ‖gradient representative point‖ ≤ slopeBound
  representative_odd : ∀ point ∈ ball base (radius / 8),
    representative (reflection normal point) = -representative point
  representative_zero : ∀ point ∈ ball base (radius / 8), point normal = 0 → representative point = 0
  representative_holder : ∀ direction, ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
    ∀ x ∈ ball base (radius / 8), ∀ y ∈ ball base (radius / 8),
      |partialD direction representative y - partialD direction representative x| ≤
        constant * dist y x ^ exponent

private theorem continuous_odd_representative_at_face_center
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (function representative : SpatialPoint → ℝ)
    (hcontinuous : ContinuousOn representative (ball base radius))
    (hrepresentative : representative =ᵐ[volume.restrict (ball base radius)] oddScalar normal function) :
    (∀ point ∈ ball base radius, representative (reflection normal point) = -representative point) ∧
    ∀ point ∈ ball base radius, point normal = 0 → representative point = 0 := by
  have hpreimage : reflection normal ⁻¹' ball base radius = ball base radius := by
    ext point
    simp only [mem_preimage, mem_ball, reflection_dist_center normal base hbase]
  have hmeasure : MeasurePreserving (reflection normal)
      (volume.restrict (ball base radius)) (volume.restrict (ball base radius)) := by
    have h := (reflection normal).measurePreserving.restrict_preimage
      (s := ball base radius) isOpen_ball.measurableSet
    rwa [hpreimage] at h
  have hparity : (representative ∘ reflection normal)
      =ᵐ[volume.restrict (ball base radius)] fun point => -representative point := by
    filter_upwards [hrepresentative, hmeasure.quasiMeasurePreserving.ae_eq_comp hrepresentative]
      with point hpoint hreflected
    change representative (reflection normal point) = oddScalar normal function (reflection normal point) at hreflected
    change representative (reflection normal point) = -representative point
    rw [hreflected, hpoint]
    exact oddScalar_reflection normal function point
  have hreflection : MapsTo (reflection normal) (ball base radius) (ball base radius) := by
    intro point hpoint
    simpa only [mem_ball, reflection_dist_center normal base hbase] using hpoint
  have hequal : ∀ point ∈ ball base radius,
      representative (reflection normal point) = -representative point :=
    Measure.eqOn_open_of_ae_eq hparity isOpen_ball
      (hcontinuous.comp (reflection normal).continuous.continuousOn hreflection) hcontinuous.neg
  refine ⟨hequal, ?_⟩
  intro point hpoint hface
  have hreflect := reflection_fix_of_normal_zero normal point hface
  have h := hequal point hpoint
  rw [hreflect] at h
  linarith

theorem exists_zero_dirichlet_profile_C1_witness
    {normal : SpatialIndex} {base : SpatialPoint} (hbase : base normal = 0)
    {outerRadius radius : ℝ} (hradius : 0 < radius) (hradii : radius ≤ outerRadius)
    {scale : ℝ} {hscale : 0 < scale} {matrix : TensorField}
    {density prescribed : SpatialPoint → ℝ}
    {graph : H1amb (ball base outerRadius ∩ upperHalfSpace normal)} {sourceBound slopeBound : ℝ}
    (hsourceBound : 0 ≤ sourceBound)
    (data : ZeroDirichletProfileWeakData normal base outerRadius radius scale hscale
      matrix density prescribed graph sourceBound slopeBound) :
    ∃ witness : ZeroDirichletProfileC1Witness normal base outerRadius radius scale hscale
      matrix density prescribed graph sourceBound slopeBound,
      witness.toZeroDirichletProfileWeakData = data := by
  obtain ⟨representative, hC1, hvalueAE, hderivativeAE, hholder⟩ :=
    exists_C1_representative_of_local_nonlinear_weak_equation base radius hradius data.ellipticFlux
      data.elliptic_continuous.measurable
      (fun point _ => metricProfileEllipticExtension_zero scale hscale _ _ _ (slopeBound + 1) point)
      data.monotonicity data.ellipticLip data.spatialLip data.monotonicity_pos
      data.ellipticLip_nonneg data.spatialLip_nonneg data.elliptic_monotone
      (fun point _ => data.elliptic_lipschitz point)
      (fun first _ second _ => data.elliptic_flux_spatial first second)
      data.extension data.extension_mem data.forcing sourceBound hsourceBound
      data.forcing_bound data.elliptic_weak_equation
  have hinner : ball base (radius / 8) ⊆ ball base radius := ball_subset_ball (by linarith)
  have houter : ball base (radius / 8) ∩ upperHalfSpace normal ⊆
      ball base outerRadius ∩ upperHalfSpace normal :=
    inter_subset_inter_left _ (hinner.trans (ball_subset_ball hradii))
  have houterMeasurable : MeasurableSet (ball base outerRadius ∩ upperHalfSpace normal) :=
    isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  have hoddValue := hvalueAE.trans (ae_restrict_of_ae_restrict_of_subset hinner data.extension_value)
  have hparity := continuous_odd_representative_at_face_center normal base hbase (radius / 8)
    (extendL2 houterMeasurable (graph 0)) representative hC1.continuousOn hoddValue
  have hgradientValue : gradient representative
      =ᵐ[volume.restrict (ball base (radius / 8))]
        vectorOfClasses (fun index => data.extension index.succ) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hinner
        (vectorOfClasses_ae (fun index => data.extension index.succ)),
      ae_all_iff.mpr hderivativeAE] with point hvector hderivative
    rw [hvector]
    ext direction
    exact (gradient_coordinate_apply representative point direction).trans (hderivative direction)
  have hboundAE : ∀ᵐ point ∂volume.restrict (ball base (radius / 8)),
      ‖gradient representative point‖ ≤ slopeBound := by
    filter_upwards [hgradientValue,
      ae_restrict_of_ae_restrict_of_subset hinner data.extension_gradient] with point heq hbound
    rwa [heq]
  have hgradientContinuous : ContinuousOn (gradient representative) (ball base (radius / 8)) := by
    change ContinuousOn (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm
      (fderiv ℝ representative point)) _
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (hC1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have hminAE : (fun point => min ‖gradient representative point‖ slopeBound)
      =ᵐ[volume.restrict (ball base (radius / 8))] fun point => ‖gradient representative point‖ :=
    hboundAE.mono fun point hpoint => min_eq_left hpoint
  have hmin := Measure.eqOn_open_of_ae_eq hminAE isOpen_ball
    (continuous_min.comp_continuousOn (hgradientContinuous.norm.prodMk continuousOn_const)) hgradientContinuous.norm
  have hbound (point : SpatialPoint) (hpoint : point ∈ ball base (radius / 8)) :
      ‖gradient representative point‖ ≤ slopeBound := by
    exact min_eq_left_iff.mp (hmin hpoint)
  exact ⟨{
    toZeroDirichletProfileWeakData := data
    representative := representative
    representative_C1 := hC1
    representative_value := hvalueAE
    representative_derivative := hderivativeAE
    representative_upper_value :=
      Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left hoddValue)
        (ae_restrict_of_ae_restrict_of_subset houter
          (oddScalar_zeroExtension_ae_on_upper houterMeasurable normal (fun _ hp => hp.2) (graph 0)))
    representative_upper_derivative := fun direction =>
      Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left
        ((hderivativeAE direction).trans
          (ae_restrict_of_ae_restrict_of_subset hinner (data.extension_derivative direction))))
            (ae_restrict_of_ae_restrict_of_subset houter
              (oddGradient_zeroExtension_ae_on_upper houterMeasurable normal (fun _ hp => hp.2) graph direction))
    representative_gradient_bound := hbound
    representative_odd := hparity.1
    representative_zero := hparity.2
    representative_holder := hholder
  }, rfl⟩

end

end JSPPenrose.CoupledWarp
