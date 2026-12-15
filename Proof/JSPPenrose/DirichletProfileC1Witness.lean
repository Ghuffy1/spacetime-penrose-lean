module

public import JSPPenrose.ProfileDirichletC1

/-! The odd profile construction retains its actual graph and weak equation. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open NeumannReflection ManifoldMixedGraph.ArtificialDirichlet NonlinearEvans

structure DirichletProfileC1Witness
    (normal : SpatialIndex) (base : SpatialPoint) (outerRadius radius : ℝ)
    (scale : ℝ) (hscale : 0 < scale) (matrix : TensorField)
    (density prescribed : SpatialPoint → ℝ) (viscosity : ℝ)
    (graph : H1amb (ball base outerRadius ∩ upperHalfSpace normal)) (sourceBound : ℝ) where
  extension : H1amb (ball base radius)
  forcing : L2D (ball base radius)
  upper_forcing : L2D (ball base radius ∩ upperHalfSpace normal)
  forcing_upper : (forcing : SpatialPoint → ℝ)
    =ᵐ[volume.restrict (ball base radius ∩ upperHalfSpace normal)] upper_forcing
  forcing_odd : (forcing : SpatialPoint → ℝ) ∘ reflection normal
    =ᵐ[volume.restrict (ball base radius)] fun point => -forcing point
  extension_mem : extension ∈ W12 (ball base radius)
  extension_value : (extension 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
    oddScalar normal (extendL2
      (isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)) (graph 0))
  extension_derivative : ∀ direction, (extension direction.succ : SpatialPoint → ℝ)
    =ᵐ[volume.restrict (ball base radius)] oddGradient normal
      (fun index => extendL2 (isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal))
        (graph index.succ)) direction
  forcing_bound : ∀ᵐ point ∂volume.restrict (ball base radius), |forcing point| ≤ sourceBound
  flux_continuous : Continuous (Function.uncurry
    (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity))
  monotonicity : ℝ
  monotonicity_pos : 0 < monotonicity
  vectorLip : ℝ
  vectorLip_nonneg : 0 ≤ vectorLip
  spatialLip : ℝ
  spatialLip_nonneg : 0 ≤ spatialLip
  flux_monotone : ∀ point first second, monotonicity * ‖first - second‖ ^ 2 ≤
    inner ℝ
      (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point first -
        dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point second)
      (first - second)
  flux_lipschitz : ∀ point first second,
    ‖dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point first -
      dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point second‖ ≤
        vectorLip * ‖first - second‖
  flux_spatial : ∀ first second vector,
    ‖dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity first vector -
      dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity second vector‖ ≤
        spatialLip * ‖first - second‖ * ‖vector‖
  weak_equation : ∀ test : SpatialPoint → ℝ, IsTestFn (ball base radius) test →
    (∫ point in ball base radius, inner ℝ
      (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point
        (vectorOfClasses (fun index => extension index.succ) point)) (gradient test point)) =
          ∫ point in ball base radius, forcing point * test point
  representative : SpatialPoint → ℝ
  representative_C1 : ContDiffOn ℝ 1 representative (ball base (radius / 8))
  representative_value : representative =ᵐ[volume.restrict (ball base (radius / 8))] extension 0
  representative_derivative : ∀ direction, (fun point => partialD direction representative point)
    =ᵐ[volume.restrict (ball base (radius / 8))] extension direction.succ
  representative_upper_value : representative
    =ᵐ[volume.restrict (ball base (radius / 8) ∩ upperHalfSpace normal)] graph 0
  representative_upper_derivative : ∀ direction, (fun point => partialD direction representative point)
    =ᵐ[volume.restrict (ball base (radius / 8) ∩ upperHalfSpace normal)] graph direction.succ
  representative_odd : ∀ point ∈ ball base (radius / 8),
    representative (reflection normal point) = -representative point
  representative_zero : ∀ point ∈ ball base (radius / 8), point normal = 0 → representative point = 0
  representative_holder : ∀ direction, ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
    ∀ x ∈ ball base (radius / 8), ∀ y ∈ ball base (radius / 8),
      |partialD direction representative y - partialD direction representative x| ≤
        constant * dist y x ^ exponent

private theorem retained_odd_representative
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
  have h := hequal point hpoint
  rw [reflection_fix_of_normal_zero normal point hface] at h
  linarith

theorem exists_dirichlet_profile_C1_witness_with_forcing
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (outerRadius radius : ℝ) (hradius : 0 < radius) (hradii : radius ≤ outerRadius)
    (scale : ℝ) (hscale : 0 < scale) (matrix : TensorField)
    (density prescribed : SpatialPoint → ℝ) (viscosity : ℝ)
    (hpositive : ∀ point, 0 ≤ point normal → (matrix point).PosDef)
    (monotonicity vectorLip spatialLip : ℝ) (hmonotonicity : 0 < monotonicity)
    (hvectorLip : 0 ≤ vectorLip) (hspatialLip : 0 ≤ spatialLip)
    (hcontinuous : Continuous (Function.uncurry
      (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity)))
    (hmonotone : ∀ point first second, monotonicity * ‖first - second‖ ^ 2 ≤
      inner ℝ
        (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point first -
          dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point second)
        (first - second))
    (hlipschitz : ∀ point first second,
      ‖dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point first -
        dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point second‖ ≤
          vectorLip * ‖first - second‖)
    (hspatial : ∀ first second vector,
      ‖dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity first vector -
        dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity second vector‖ ≤
          spatialLip * ‖first - second‖ * ‖vector‖)
    (graph : H1amb (ball base outerRadius ∩ upperHalfSpace normal))
    (hgraph : graph ∈ H01 (ball base outerRadius ∩ upperHalfSpace normal))
    (forcing : L2D (ball base radius ∩ upperHalfSpace normal))
    (sourceBound : ℝ) (hsourceBound : 0 ≤ sourceBound)
    (hforcing : ∀ᵐ point ∂volume.restrict (ball base radius ∩ upperHalfSpace normal),
      |forcing point| ≤ sourceBound)
    (hequation : ∀ test : SpatialPoint → ℝ,
      IsTestFn (ball base radius ∩ upperHalfSpace normal) test →
        (∫ point in ball base radius ∩ upperHalfSpace normal,
          inner ℝ (metricViscousProfileFlux scale hscale
            (fun point => positiveMatrixFrame (matrix point)) density prescribed viscosity point
              (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) =
            ∫ point in ball base radius ∩ upperHalfSpace normal, forcing point * test point) :
    ∃ witness : DirichletProfileC1Witness normal base outerRadius radius scale hscale
      matrix density prescribed viscosity graph sourceBound, witness.upper_forcing = forcing := by
  obtain ⟨extension, extendedForcing, hextension, hvalue, hderivative, hsource, hforcingFormula, hweak⟩ :=
    exists_odd_profile_weak_extension_with_forcing normal base hbase outerRadius radius hradii scale hscale matrix
      density prescribed viscosity hpositive vectorLip hvectorLip hcontinuous hlipschitz
      graph hgraph forcing sourceBound hsourceBound hforcing hequation
  have hupperMeasurable : MeasurableSet (ball base radius ∩ upperHalfSpace normal) :=
    isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  have hforcingOdd : (extendedForcing : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)]
        oddScalar normal (extendL2 hupperMeasurable forcing) :=
    hforcingFormula.trans (ae_restrict_of_ae
      (oddScalar_zeroExtension_signed_ae hupperMeasurable normal (fun _ hp => hp.2) forcing).symm)
  have hforcingUpper : (extendedForcing : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius ∩ upperHalfSpace normal)] forcing :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left hforcingOdd)
      (oddScalar_zeroExtension_ae_on_upper hupperMeasurable normal (fun _ hp => hp.2) forcing)
  have hpreimage : reflection normal ⁻¹' ball base radius = ball base radius := by
    ext point
    simp only [mem_preimage, mem_ball, reflection_dist_center normal base hbase]
  have hmeasure : MeasurePreserving (reflection normal)
      (volume.restrict (ball base radius)) (volume.restrict (ball base radius)) := by
    have h := (reflection normal).measurePreserving.restrict_preimage
      (s := ball base radius) isOpen_ball.measurableSet
    rwa [hpreimage] at h
  have hforcingParity : (extendedForcing : SpatialPoint → ℝ) ∘ reflection normal
      =ᵐ[volume.restrict (ball base radius)] fun point => -extendedForcing point := by
    filter_upwards [hforcingOdd, hmeasure.quasiMeasurePreserving.ae_eq_comp hforcingOdd]
      with point hpoint hreflected
    change extendedForcing (reflection normal point) =
      oddScalar normal (extendL2 hupperMeasurable forcing) (reflection normal point) at hreflected
    change extendedForcing (reflection normal point) = -extendedForcing point
    rw [hreflected, hpoint]
    exact oddScalar_reflection normal (extendL2 hupperMeasurable forcing) point
  let flux := dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity
  obtain ⟨representative, hC1, hvalueAE, hderivativeAE, hholder⟩ :=
    exists_C1_representative_of_local_nonlinear_weak_equation base radius hradius flux hcontinuous.measurable
      (fun point _ => metricViscousProfileFlux_zero scale hscale _ _ _ viscosity point)
      monotonicity vectorLip spatialLip hmonotonicity hvectorLip hspatialLip
      (fun point _ => hmonotone point) (fun point _ => hlipschitz point)
      (fun first _ second _ => hspatial first second) extension hextension extendedForcing
      sourceBound hsourceBound hsource hweak
  have hinner : ball base (radius / 8) ⊆ ball base radius := ball_subset_ball (by linarith)
  have houter : ball base (radius / 8) ∩ upperHalfSpace normal ⊆
      ball base outerRadius ∩ upperHalfSpace normal :=
    inter_subset_inter_left _ (hinner.trans (ball_subset_ball hradii))
  have houterMeasurable : MeasurableSet (ball base outerRadius ∩ upperHalfSpace normal) :=
    isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  have hoddValue := hvalueAE.trans (ae_restrict_of_ae_restrict_of_subset hinner hvalue)
  have hparity := retained_odd_representative normal base hbase (radius / 8)
    (extendL2 houterMeasurable (graph 0)) representative hC1.continuousOn hoddValue
  refine ⟨{
    extension := extension
    forcing := extendedForcing
    upper_forcing := forcing
    forcing_upper := hforcingUpper
    forcing_odd := hforcingParity
    extension_mem := hextension
    extension_value := hvalue
    extension_derivative := hderivative
    forcing_bound := hsource
    flux_continuous := hcontinuous
    monotonicity := monotonicity
    monotonicity_pos := hmonotonicity
    vectorLip := vectorLip
    vectorLip_nonneg := hvectorLip
    spatialLip := spatialLip
    spatialLip_nonneg := hspatialLip
    flux_monotone := hmonotone
    flux_lipschitz := hlipschitz
    flux_spatial := hspatial
    weak_equation := hweak
    representative := representative
    representative_C1 := hC1
    representative_value := hvalueAE
    representative_derivative := hderivativeAE
    representative_upper_value := ?_
    representative_upper_derivative := ?_
    representative_odd := hparity.1
    representative_zero := hparity.2
    representative_holder := hholder
  }, rfl⟩
  · exact Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left hoddValue)
      (ae_restrict_of_ae_restrict_of_subset houter
        (oddScalar_zeroExtension_ae_on_upper houterMeasurable normal (fun _ hp => hp.2) (graph 0)))
  · intro direction
    have hoddDerivative := (hderivativeAE direction).trans
      (ae_restrict_of_ae_restrict_of_subset hinner (hderivative direction))
    exact Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left hoddDerivative)
      (ae_restrict_of_ae_restrict_of_subset houter
        (oddGradient_zeroExtension_ae_on_upper houterMeasurable normal (fun _ hp => hp.2) graph direction))

theorem exists_dirichlet_profile_C1_witness
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (outerRadius radius : ℝ) (hradius : 0 < radius) (hradii : radius ≤ outerRadius)
    (scale : ℝ) (hscale : 0 < scale) (matrix : TensorField)
    (density prescribed : SpatialPoint → ℝ) (viscosity : ℝ)
    (hpositive : ∀ point, 0 ≤ point normal → (matrix point).PosDef)
    (monotonicity vectorLip spatialLip : ℝ) (hmonotonicity : 0 < monotonicity)
    (hvectorLip : 0 ≤ vectorLip) (hspatialLip : 0 ≤ spatialLip)
    (hcontinuous : Continuous (Function.uncurry
      (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity)))
    (hmonotone : ∀ point first second, monotonicity * ‖first - second‖ ^ 2 ≤
      inner ℝ
        (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point first -
          dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point second)
        (first - second))
    (hlipschitz : ∀ point first second,
      ‖dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point first -
        dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point second‖ ≤
          vectorLip * ‖first - second‖)
    (hspatial : ∀ first second vector,
      ‖dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity first vector -
        dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity second vector‖ ≤
          spatialLip * ‖first - second‖ * ‖vector‖)
    (graph : H1amb (ball base outerRadius ∩ upperHalfSpace normal))
    (hgraph : graph ∈ H01 (ball base outerRadius ∩ upperHalfSpace normal))
    (forcing : L2D (ball base radius ∩ upperHalfSpace normal))
    (sourceBound : ℝ) (hsourceBound : 0 ≤ sourceBound)
    (hforcing : ∀ᵐ point ∂volume.restrict (ball base radius ∩ upperHalfSpace normal),
      |forcing point| ≤ sourceBound)
    (hequation : ∀ test : SpatialPoint → ℝ,
      IsTestFn (ball base radius ∩ upperHalfSpace normal) test →
        (∫ point in ball base radius ∩ upperHalfSpace normal,
          inner ℝ (metricViscousProfileFlux scale hscale
            (fun point => positiveMatrixFrame (matrix point)) density prescribed viscosity point
              (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) =
            ∫ point in ball base radius ∩ upperHalfSpace normal, forcing point * test point) :
    Nonempty (DirichletProfileC1Witness normal base outerRadius radius scale hscale
      matrix density prescribed viscosity graph sourceBound) := by
  obtain ⟨witness, _hforcing⟩ := exists_dirichlet_profile_C1_witness_with_forcing normal base hbase
    outerRadius radius hradius hradii scale hscale matrix density prescribed viscosity hpositive
    monotonicity vectorLip spatialLip hmonotonicity hvectorLip hspatialLip hcontinuous hmonotone
    hlipschitz hspatial graph hgraph forcing sourceBound hsourceBound hforcing hequation
  exact ⟨witness⟩

end

end JSPPenrose.CoupledWarp
