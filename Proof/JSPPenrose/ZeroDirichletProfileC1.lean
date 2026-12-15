module

public import JSPPenrose.ProfileDirichletC1
public import JSPPenrose.ZeroDirichletProfileStructure

/-! Bounded gradients give a C1 odd representative at zero viscosity. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff ENNReal NNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open NeumannReflection ManifoldMixedGraph.ArtificialDirichlet NonlinearEvans ViscousJangReflection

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

theorem exists_zero_profile_dirichlet_C1_representative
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
    ∃ representative : SpatialPoint → ℝ,
      ContDiffOn ℝ 1 representative (ball base (radius / 8)) ∧
      (representative =ᵐ[volume.restrict (ball base (radius / 8) ∩ upperHalfSpace normal)] graph 0) ∧
      (∀ direction, (fun point => partialD direction representative point)
        =ᵐ[volume.restrict (ball base (radius / 8) ∩ upperHalfSpace normal)] graph direction.succ) ∧
      (∀ point ∈ ball base (radius / 8), representative (reflection normal point) = -representative point) ∧
      (∀ point ∈ ball base (radius / 8), point normal = 0 → representative point = 0) ∧
      ∀ direction, ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
        ∀ x ∈ ball base (radius / 8), ∀ y ∈ ball base (radius / 8),
          |partialD direction representative y - partialD direction representative x| ≤
            constant * dist y x ^ exponent := by
  obtain ⟨extension, extendedForcing, hextension, hvalue, hderivative, hsource, hweak⟩ :=
    exists_odd_profile_weak_extension normal base hbase outerRadius radius hradii scale hscale matrix
      density prescribed 0 hpositive vectorLip hvectorLip hcontinuous hlipschitz
      graph hgraph forcing sourceBound hsourceBound hforcing hequation
  let reflected : SpatialPoint → CovariantTensor := reflectedMatrix normal matrix
  let weight := evenExtension normal density
  let value := evenExtension normal prescribed
  let frame := fun point => positiveMatrixFrame (reflected point)
  let flux := metricProfileEllipticExtension scale hscale frame weight value slopeBound
  have hpositiveAt : ∀ point, (reflected point).PosDef := reflectedMatrix_posDef normal matrix hpositive
  have hframe := positiveMatrixFrame_continuous reflected hmatrix (fun point => (hpositiveAt point).posSemidef)
  obtain ⟨monotonicity, hmonotonicity, hmonotone⟩ := exists_metricProfileEllipticExtension_ellipticity
    reflected weight value hmatrix hdensity hprescribed (fun point => (hpositiveAt point).posSemidef)
    (closedBall base radius) (isCompact_closedBall base radius) ⟨base, mem_closedBall_self hradius.le⟩
    (fun point _ => hpositiveAt point) hdensityPositive scale hscale slopeBound hslopeBound
  obtain ⟨tailLip, _htailPositive, htailLip⟩ := exists_radialSlopeTail_lipschitz slopeBound
  have hfluxContinuous : Continuous (Function.uncurry flux) :=
    metricProfileEllipticExtension_continuous scale hscale frame hframe weight value hdensity hprescribed slopeBound
  have hextendedGradient := reflected_graph_gradient_bound normal base hbase outerRadius radius slopeBound
    hslopeBound graph extension hderivative hgradient
  have hfluxAE : ∀ᵐ point ∂volume.restrict (ball base radius),
      flux point (vectorOfClasses (fun index => extension index.succ) point) =
        dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point
          (vectorOfClasses (fun index => extension index.succ) point) := by
    filter_upwards [hextendedGradient] with point hpoint
    exact metricProfileEllipticExtension_eq scale hscale frame weight value slopeBound hslopeBound point _ hpoint
  have hextendedWeak (test : SpatialPoint → ℝ) (htest : IsTestFn (ball base radius) test) :
      (∫ point in ball base radius, inner ℝ
        (flux point (vectorOfClasses (fun index => extension index.succ) point)) (gradient test point)) =
        ∫ point in ball base radius, extendedForcing point * test point := by
    apply Eq.trans (integral_congr_ae ?_) (hweak test htest)
    filter_upwards [hfluxAE] with point hpoint
    rw [hpoint]
  have hfluxLip (point first second : SpatialPoint) :
      ‖flux point first - flux point second‖ ≤ (vectorLip + tailLip) * ‖first - second‖ := by
    have hsplit : flux point first - flux point second =
        (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point first -
          dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point second) +
        (radialSlopeTail slopeBound first - radialSlopeTail slopeBound second) := by
      change (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point first + _) -
        (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point second + _) = _
      abel
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add (hlipschitz point first second)
      (htailLip.norm_sub_le first second)).trans_eq (by ring))
  have hfluxSpatial (first second vector : SpatialPoint) :
      ‖flux first vector - flux second vector‖ ≤ spatialLip * ‖first - second‖ * ‖vector‖ := by
    change ‖metricProfileEllipticExtension scale hscale frame weight value slopeBound first vector -
      metricProfileEllipticExtension scale hscale frame weight value slopeBound second vector‖ ≤ _
    rw [metricProfileEllipticExtension_spatial_difference]
    exact hspatial first second vector
  obtain ⟨representative, hC1, hvalueAE, hderivativeAE, hholder⟩ :=
    exists_C1_representative_of_local_nonlinear_weak_equation base radius hradius flux hfluxContinuous.measurable
      (fun point _ => metricProfileEllipticExtension_zero scale hscale frame weight value slopeBound point)
      monotonicity (vectorLip + tailLip) spatialLip hmonotonicity (by positivity) hspatialLip
      hmonotone (fun point _ => hfluxLip point) (fun first _ second _ => hfluxSpatial first second)
      extension hextension extendedForcing sourceBound hsourceBound hsource hextendedWeak
  have hinner : ball base (radius / 8) ⊆ ball base radius := ball_subset_ball (by linarith)
  have houter : ball base (radius / 8) ∩ upperHalfSpace normal ⊆
      ball base outerRadius ∩ upperHalfSpace normal :=
    inter_subset_inter_left _ (hinner.trans (ball_subset_ball hradii))
  have houterMeasurable : MeasurableSet (ball base outerRadius ∩ upperHalfSpace normal) :=
    isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  have hoddValue := hvalueAE.trans (ae_restrict_of_ae_restrict_of_subset hinner hvalue)
  have hparity := continuous_odd_representative_at_face_center normal base hbase (radius / 8)
    (extendL2 houterMeasurable (graph 0)) representative hC1.continuousOn hoddValue
  refine ⟨representative, hC1, ?_, ?_, hparity.1, hparity.2, hholder⟩
  · exact Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left hoddValue)
      (ae_restrict_of_ae_restrict_of_subset houter
        (oddScalar_zeroExtension_ae_on_upper houterMeasurable normal (fun _ hp => hp.2) (graph 0)))
  · intro direction
    have hoddDerivative := (hderivativeAE direction).trans
      (ae_restrict_of_ae_restrict_of_subset hinner (hderivative direction))
    exact Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left hoddDerivative)
      (ae_restrict_of_ae_restrict_of_subset houter
        (oddGradient_zeroExtension_ae_on_upper houterMeasurable normal (fun _ hp => hp.2) graph direction))

theorem exists_zero_profile_dirichlet_C1_of_upper_coefficients
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (outerRadius radius : ℝ) (hradius : 0 < radius) (hradii : radius ≤ outerRadius)
    (scale : ℝ) (hscale : 0 < scale)
    (matrix : SpatialPoint → CovariantTensor) (density prescribed : SpatialPoint → ℝ)
    (ellipticity densityLower densityUpper matrixBound matrixLip densityLip prescribedLip slopeBound : ℝ)
    (hellipticity : 0 < ellipticity) (hdensityLower : 0 < densityLower)
    (hdensityUpper : 0 ≤ densityUpper) (hmatrixBound : 0 ≤ matrixBound)
    (hmatrixLip : 0 ≤ matrixLip) (hdensityLip : 0 ≤ densityLip)
    (hprescribedLip : 0 ≤ prescribedLip) (hslopeBound : 0 ≤ slopeBound)
    (hpositive : ∀ point, 0 ≤ point normal → (matrix point).PosDef)
    (hcoercive : ∀ point, 0 ≤ point normal → ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ vector (Elliptic.matrixCLM (matrix point) vector))
    (hentries : ∀ point, 0 ≤ point normal → ∀ row column,
      |matrix point row column| ≤ matrixBound)
    (hmatrix : ∀ row column, ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
      |matrix first row column - matrix second row column| ≤ matrixLip * ‖first - second‖)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point, point normal = 0 → matrix point row column = 0)
    (hdensityLowerAt : ∀ point, 0 ≤ point normal → densityLower ≤ density point)
    (hdensityUpperAt : ∀ point, 0 ≤ point normal → |density point| ≤ densityUpper)
    (hdensity : ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
      |density first - density second| ≤ densityLip * ‖first - second‖)
    (hprescribed : ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
      |prescribed first - prescribed second| ≤ prescribedLip * ‖first - second‖)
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
    ∃ representative : SpatialPoint → ℝ,
      ContDiffOn ℝ 1 representative (ball base (radius / 8)) ∧
      (representative =ᵐ[volume.restrict (ball base (radius / 8) ∩ upperHalfSpace normal)] graph 0) ∧
      (∀ direction, (fun point => partialD direction representative point)
        =ᵐ[volume.restrict (ball base (radius / 8) ∩ upperHalfSpace normal)] graph direction.succ) ∧
      (∀ point ∈ ball base (radius / 8), representative (reflection normal point) = -representative point) ∧
      (∀ point ∈ ball base (radius / 8), point normal = 0 → representative point = 0) ∧
      ∀ direction, ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
        ∀ x ∈ ball base (radius / 8), ∀ y ∈ ball base (radius / 8),
          |partialD direction representative y - partialD direction representative x| ≤
            constant * dist y x ^ exponent := by
  obtain ⟨vectorLip, hvectorLip, spatialLip, hspatialLip, hmatrixContinuous, hdensityContinuous,
    hprescribedContinuous, hcontinuous, _hzero, hlipschitz, hspatial⟩ :=
    exists_zero_dirichlet_reflected_profile_bounds normal scale hscale matrix density prescribed
      ellipticity densityLower densityUpper matrixBound matrixLip densityLip prescribedLip
      hellipticity hdensityLower hdensityUpper hmatrixBound hmatrixLip hdensityLip hprescribedLip
      hpositive hcoercive hentries hmatrix hmixed hdensityLowerAt hdensityUpperAt hdensity hprescribed
  have hdensityPositive (point : SpatialPoint) (_hpoint : point ∈ closedBall base radius) :
      0 < evenExtension normal density point :=
    hdensityLower.trans_le ((reflectedDensity_bounds normal density densityLower densityUpper
      hdensityLowerAt hdensityUpperAt point).1)
  exact exists_zero_profile_dirichlet_C1_representative normal base hbase outerRadius radius hradius hradii
    scale hscale matrix density prescribed slopeBound hslopeBound hpositive vectorLip spatialLip
    hvectorLip hspatialLip hmatrixContinuous hdensityContinuous hprescribedContinuous
    hdensityPositive hcontinuous hlipschitz hspatial graph hgraph hgradient forcing sourceBound
    hsourceBound hforcing hequation

end

end JSPPenrose.CoupledWarp
