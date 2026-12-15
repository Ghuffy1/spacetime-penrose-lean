module

public import JSPPenrose.ZeroDirichletProfileC1

/-! The zero-viscosity reflection retains its actual equation and bounded gradient. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff ENNReal NNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open NeumannReflection ManifoldMixedGraph.ArtificialDirichlet NonlinearEvans

structure ZeroDirichletProfileWeakData
    (normal : SpatialIndex) (base : SpatialPoint) (outerRadius radius : ℝ)
    (scale : ℝ) (hscale : 0 < scale) (matrix : TensorField)
    (density prescribed : SpatialPoint → ℝ)
    (graph : H1amb (ball base outerRadius ∩ upperHalfSpace normal)) (sourceBound slopeBound : ℝ) where
  slopeBound_nonneg : 0 ≤ slopeBound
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
  extension_gradient : ∀ᵐ point ∂volume.restrict (ball base radius),
    ‖vectorOfClasses (fun index => extension index.succ) point‖ ≤ slopeBound
  forcing_bound : ∀ᵐ point ∂volume.restrict (ball base radius), |forcing point| ≤ sourceBound
  flux_continuous : Continuous (Function.uncurry
    (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0))
  vectorLip : ℝ
  vectorLip_nonneg : 0 ≤ vectorLip
  spatialLip : ℝ
  spatialLip_nonneg : 0 ≤ spatialLip
  flux_lipschitz : ∀ point first second,
    ‖dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point first -
      dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point second‖ ≤
        vectorLip * ‖first - second‖
  flux_spatial : ∀ first second vector,
    ‖dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 first vector -
      dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 second vector‖ ≤
        spatialLip * ‖first - second‖ * ‖vector‖
  weak_equation : ∀ test : SpatialPoint → ℝ, IsTestFn (ball base radius) test →
    (∫ point in ball base radius, inner ℝ
      (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point
        (vectorOfClasses (fun index => extension index.succ) point)) (gradient test point)) =
          ∫ point in ball base radius, forcing point * test point
  monotonicity : ℝ
  monotonicity_pos : 0 < monotonicity
  ellipticLip : ℝ
  ellipticLip_nonneg : 0 ≤ ellipticLip
  elliptic_continuous : Continuous (Function.uncurry
    (metricProfileEllipticExtension scale hscale
      (fun point => positiveMatrixFrame (reflectedMatrix normal matrix point))
      (evenExtension normal density) (evenExtension normal prescribed) (slopeBound + 1)))
  elliptic_monotone : ∀ point ∈ closedBall base radius, ∀ first second,
    monotonicity * ‖first - second‖ ^ 2 ≤ inner ℝ
      (metricProfileEllipticExtension scale hscale
          (fun point => positiveMatrixFrame (reflectedMatrix normal matrix point))
          (evenExtension normal density) (evenExtension normal prescribed) (slopeBound + 1) point first -
        metricProfileEllipticExtension scale hscale
          (fun point => positiveMatrixFrame (reflectedMatrix normal matrix point))
          (evenExtension normal density) (evenExtension normal prescribed) (slopeBound + 1) point second)
      (first - second)
  elliptic_lipschitz : ∀ point first second,
    ‖metricProfileEllipticExtension scale hscale
        (fun point => positiveMatrixFrame (reflectedMatrix normal matrix point))
        (evenExtension normal density) (evenExtension normal prescribed) (slopeBound + 1) point first -
      metricProfileEllipticExtension scale hscale
        (fun point => positiveMatrixFrame (reflectedMatrix normal matrix point))
        (evenExtension normal density) (evenExtension normal prescribed) (slopeBound + 1) point second‖ ≤
      ellipticLip * ‖first - second‖

namespace ZeroDirichletProfileWeakData

variable {normal : SpatialIndex} {base : SpatialPoint} {outerRadius radius : ℝ}
  {scale : ℝ} {hscale : 0 < scale} {matrix : TensorField}
  {density prescribed : SpatialPoint → ℝ}
  {graph : H1amb (ball base outerRadius ∩ upperHalfSpace normal)} {sourceBound slopeBound : ℝ}

def ellipticFlux
    (_data : ZeroDirichletProfileWeakData normal base outerRadius radius scale hscale
      matrix density prescribed graph sourceBound slopeBound) (point slope : SpatialPoint) : SpatialPoint :=
  metricProfileEllipticExtension scale hscale
    (fun point => positiveMatrixFrame (reflectedMatrix normal matrix point))
    (evenExtension normal density) (evenExtension normal prescribed) (slopeBound + 1) point slope

theorem elliptic_flux_eq_ae
    (data : ZeroDirichletProfileWeakData normal base outerRadius radius scale hscale
      matrix density prescribed graph sourceBound slopeBound) :
    ∀ᵐ point ∂volume.restrict (ball base radius),
      data.ellipticFlux point (vectorOfClasses (fun index => data.extension index.succ) point) =
        dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point
          (vectorOfClasses (fun index => data.extension index.succ) point) := by
  filter_upwards [data.extension_gradient] with point hpoint
  exact metricProfileEllipticExtension_eq scale hscale _ _ _ (slopeBound + 1)
    (by linarith [data.slopeBound_nonneg]) point _ (by linarith)

theorem elliptic_flux_spatial
    (data : ZeroDirichletProfileWeakData normal base outerRadius radius scale hscale
      matrix density prescribed graph sourceBound slopeBound) (first second vector : SpatialPoint) :
    ‖data.ellipticFlux first vector - data.ellipticFlux second vector‖ ≤
      data.spatialLip * ‖first - second‖ * ‖vector‖ := by
  change ‖metricProfileEllipticExtension scale hscale _ _ _ (slopeBound + 1) first vector -
    metricProfileEllipticExtension scale hscale _ _ _ (slopeBound + 1) second vector‖ ≤ _
  rw [metricProfileEllipticExtension_spatial_difference]
  exact data.flux_spatial first second vector

theorem elliptic_weak_equation
    (data : ZeroDirichletProfileWeakData normal base outerRadius radius scale hscale
      matrix density prescribed graph sourceBound slopeBound)
    (test : SpatialPoint → ℝ) (htest : IsTestFn (ball base radius) test) :
    (∫ point in ball base radius, inner ℝ
      (data.ellipticFlux point (vectorOfClasses (fun index => data.extension index.succ) point))
        (gradient test point)) = ∫ point in ball base radius, data.forcing point * test point := by
  apply Eq.trans (integral_congr_ae ?_) (data.weak_equation test htest)
  filter_upwards [data.elliptic_flux_eq_ae] with point hpoint
  rw [hpoint]

end ZeroDirichletProfileWeakData

private theorem reflected_graph_gradient_bound
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (outerRadius radius bound : ℝ) (hbound : 0 ≤ bound)
    (graph : H1amb (ball base outerRadius ∩ upperHalfSpace normal))
    (extension : H1amb (ball base radius))
    (hderivative : ∀ direction, (extension direction.succ : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] oddGradient normal
        (fun index => extendL2 (isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal))
          (graph index.succ)) direction)
    (hgradient : ∀ᵐ point ∂volume.restrict (ball base outerRadius ∩ upperHalfSpace normal),
      ‖vectorOfClasses (fun index => graph index.succ) point‖ ≤ bound) :
    ∀ᵐ point ∂volume.restrict (ball base radius),
      ‖vectorOfClasses (fun index => extension index.succ) point‖ ≤ bound := by
  let outer := ball base outerRadius ∩ upperHalfSpace normal
  have houter : MeasurableSet outer := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  let derivative := fun index : SpatialIndex => (extendL2 houter (graph index.succ) : SpatialPoint → ℝ)
  let vector := fun point => (WithLp.toLp 2 (fun index => derivative index point) : SpatialPoint)
  have hbounded : ∀ᵐ point ∂volume, ‖vector point‖ ≤ bound := by
    have hlocal := (ae_restrict_iff' houter).mp hgradient
    have hvector := (ae_restrict_iff' houter).mp (vectorOfClasses_ae (fun index => graph index.succ))
    filter_upwards [hlocal, hvector,
      ae_all_iff.mpr (fun index : SpatialIndex => coeFn_extendL2 houter (graph index.succ))]
      with point hlocalPoint hvectorPoint hextended
    by_cases hp : point ∈ outer
    · have heq : vector point = vectorOfClasses (fun index => graph index.succ) point := by
        rw [hvectorPoint hp]
        ext index
        change derivative index point = graph index.succ point
        exact (hextended index).trans (indicator_of_mem hp _)
      rw [heq]
      exact hlocalPoint hp
    · have heq : vector point = 0 := by
        ext index
        change derivative index point = 0
        exact (hextended index).trans (indicator_of_notMem hp _)
      rw [heq, norm_zero]
      exact hbound
  have hreflected := (reflection normal).measurePreserving.quasiMeasurePreserving.ae hbounded
  filter_upwards [ae_all_iff.mpr hderivative,
    ae_restrict_of_ae (ae_all_iff.mpr (fun direction =>
      oddGradient_zeroExtension_signed_ae houter normal (fun _ hp => hp.2) graph direction)),
    vectorOfClasses_ae (fun index => extension index.succ),
    ae_restrict_of_ae hbounded, ae_restrict_of_ae hreflected]
    with point hderivativePoint hoddPoint hvectorPoint hboundPoint hreflectedPoint
  rw [hvectorPoint]
  by_cases hp : 0 ≤ point normal
  · have heq : (WithLp.toLp 2 (fun index => extension index.succ point) : SpatialPoint) = vector point := by
      ext index
      change extension index.succ point = derivative index point
      rw [hderivativePoint index, hoddPoint index, signedExtension_of_nonneg normal _ _ hp]
    rw [heq]
    exact hboundPoint
  · have heq : (WithLp.toLp 2 (fun index => extension index.succ point) : SpatialPoint) =
        -reflection normal (vector (reflection normal point)) := by
      ext index
      change extension index.succ point = (-reflection normal (vector (reflection normal point))) index
      rw [hderivativePoint index, hoddPoint index]
      simp only [signedExtension_of_neg normal _ _ (lt_of_not_ge hp), PiLp.neg_apply,
        reflection_apply, PiLp.toLp_apply, neg_mul, derivative, vector]
    rw [heq, norm_neg, (reflection normal).norm_map]
    exact hreflectedPoint

theorem exists_zero_dirichlet_profile_weak_data
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (outerRadius radius : ℝ) (hradius : 0 < radius) (hradii : radius ≤ outerRadius)
    (scale : ℝ) (hscale : 0 < scale) (matrix : SpatialPoint → CovariantTensor)
    (density prescribed : SpatialPoint → ℝ) (slopeBound : ℝ) (hslopeBound : 0 ≤ slopeBound)
    (hpositive : ∀ point, 0 ≤ point normal → (matrix point).PosDef)
    (vectorLip spatialLip : ℝ) (hvectorLip : 0 ≤ vectorLip) (hspatialLip : 0 ≤ spatialLip)
    (hmatrix : Continuous (reflectedMatrix normal matrix))
    (hdensity : Continuous (evenExtension normal density))
    (hprescribed : Continuous (evenExtension normal prescribed))
    (hdensityPositive : ∀ point ∈ closedBall base radius, 0 < evenExtension normal density point)
    (hcontinuous : Continuous (Function.uncurry
      (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0)))
    (hlipschitz : ∀ point first second,
      ‖dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point first -
        dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point second‖ ≤
          vectorLip * ‖first - second‖)
    (hspatial : ∀ first second vector,
      ‖dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 first vector -
        dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 second vector‖ ≤
          spatialLip * ‖first - second‖ * ‖vector‖)
    (graph : H1amb (ball base outerRadius ∩ upperHalfSpace normal))
    (hgraph : graph ∈ H01 (ball base outerRadius ∩ upperHalfSpace normal))
    (hgradient : ∀ᵐ point ∂volume.restrict (ball base outerRadius ∩ upperHalfSpace normal),
      ‖vectorOfClasses (fun index => graph index.succ) point‖ ≤ slopeBound)
    (forcing : L2D (ball base radius ∩ upperHalfSpace normal))
    (sourceBound : ℝ) (hsourceBound : 0 ≤ sourceBound)
    (hforcing : ∀ᵐ point ∂volume.restrict (ball base radius ∩ upperHalfSpace normal),
      |forcing point| ≤ sourceBound)
    (hequation : ∀ test : SpatialPoint → ℝ,
      IsTestFn (ball base radius ∩ upperHalfSpace normal) test →
        (∫ point in ball base radius ∩ upperHalfSpace normal,
          inner ℝ (metricViscousProfileFlux scale hscale
            (fun point => positiveMatrixFrame (matrix point)) density prescribed 0 point
              (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) =
            ∫ point in ball base radius ∩ upperHalfSpace normal, forcing point * test point) :
    ∃ data : ZeroDirichletProfileWeakData normal base outerRadius radius scale hscale
      matrix density prescribed graph sourceBound slopeBound, data.upper_forcing = forcing := by
  obtain ⟨extension, extendedForcing, hextension, hvalue, hderivative, hsource, hforcingFormula, hweak⟩ :=
    exists_odd_profile_weak_extension_with_forcing normal base hbase outerRadius radius hradii scale hscale matrix
      density prescribed 0 hpositive vectorLip hvectorLip hcontinuous hlipschitz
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
  let reflected : SpatialPoint → CovariantTensor := reflectedMatrix normal matrix
  let weight := evenExtension normal density
  let value := evenExtension normal prescribed
  let frame := fun point => positiveMatrixFrame (reflected point)
  let threshold := slopeBound + 1
  let flux := metricProfileEllipticExtension scale hscale frame weight value threshold
  have hthreshold : 0 ≤ threshold := by dsimp only [threshold]; linarith
  have hpositiveAt : ∀ point, (reflected point).PosDef := reflectedMatrix_posDef normal matrix hpositive
  have hframe := positiveMatrixFrame_continuous reflected hmatrix (fun point => (hpositiveAt point).posSemidef)
  obtain ⟨monotonicity, hmonotonicity, hmonotone⟩ := exists_metricProfileEllipticExtension_ellipticity
    reflected weight value hmatrix hdensity hprescribed (fun point => (hpositiveAt point).posSemidef)
    (closedBall base radius) (isCompact_closedBall base radius) ⟨base, mem_closedBall_self hradius.le⟩
    (fun point _ => hpositiveAt point) hdensityPositive scale hscale threshold hthreshold
  obtain ⟨tailLip, _htailPositive, htailLip⟩ := exists_radialSlopeTail_lipschitz threshold
  have hfluxContinuous : Continuous (Function.uncurry flux) :=
    metricProfileEllipticExtension_continuous scale hscale frame hframe weight value hdensity hprescribed threshold
  have hextendedGradient := reflected_graph_gradient_bound normal base hbase outerRadius radius slopeBound
    hslopeBound graph extension hderivative hgradient
  have hfluxLip (point first second : SpatialPoint) :
      ‖flux point first - flux point second‖ ≤ (vectorLip + tailLip) * ‖first - second‖ := by
    have hsplit : flux point first - flux point second =
        (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point first -
          dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point second) +
        (radialSlopeTail threshold first - radialSlopeTail threshold second) := by
      change (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point first + _) -
        (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point second + _) = _
      abel
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add (hlipschitz point first second)
      (htailLip.norm_sub_le first second)).trans_eq (by ring))
  exact ⟨{
    slopeBound_nonneg := hslopeBound
    extension := extension
    forcing := extendedForcing
    upper_forcing := forcing
    forcing_upper := hforcingUpper
    forcing_odd := hforcingParity
    extension_mem := hextension
    extension_value := hvalue
    extension_derivative := hderivative
    extension_gradient := hextendedGradient
    forcing_bound := hsource
    flux_continuous := hcontinuous
    vectorLip := vectorLip
    vectorLip_nonneg := hvectorLip
    spatialLip := spatialLip
    spatialLip_nonneg := hspatialLip
    flux_lipschitz := hlipschitz
    flux_spatial := hspatial
    weak_equation := hweak
    monotonicity := monotonicity
    monotonicity_pos := hmonotonicity
    ellipticLip := vectorLip + tailLip
    ellipticLip_nonneg := by positivity
    elliptic_continuous := hfluxContinuous
    elliptic_monotone := hmonotone
    elliptic_lipschitz := hfluxLip
  }, rfl⟩

end

end JSPPenrose.CoupledWarp
