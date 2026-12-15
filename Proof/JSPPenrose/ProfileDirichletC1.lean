module

public import JSPPenrose.ProfileDirichletWeak
public import JSPPenrose.ProfileDirichletStructure
public import JSPPenrose.NonlinearLocalC1
public import JSPPenrose.ArtificialDirichletTrace

/-! The actual odd-reflected profile solution has a C1 zero-trace representative. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open NeumannReflection ManifoldMixedGraph.ArtificialDirichlet NonlinearEvans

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

theorem exists_profile_dirichlet_C1_representative
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (outerRadius radius : ℝ) (hradius : 0 < radius) (hradii : radius ≤ outerRadius)
    (scale : ℝ) (hscale : 0 < scale) (matrix : SpatialPoint → CovariantTensor)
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
      density prescribed viscosity hpositive vectorLip hvectorLip hcontinuous hlipschitz
      graph hgraph forcing sourceBound hsourceBound hforcing hequation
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

theorem exists_profile_dirichlet_C1_of_upper_coefficients
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (outerRadius radius : ℝ) (hradius : 0 < radius) (hradii : radius ≤ outerRadius)
    (scale : ℝ) (hscale : 0 < scale)
    (matrix : SpatialPoint → CovariantTensor) (density prescribed : SpatialPoint → ℝ)
    (ellipticity densityLower densityUpper matrixBound matrixLip densityLip prescribedLip viscosity : ℝ)
    (hellipticity : 0 < ellipticity) (hdensityLower : 0 < densityLower)
    (hdensityUpper : 0 ≤ densityUpper) (hmatrixBound : 0 ≤ matrixBound)
    (hmatrixLip : 0 ≤ matrixLip) (hdensityLip : 0 ≤ densityLip)
    (hprescribedLip : 0 ≤ prescribedLip) (hviscosity : 0 < viscosity)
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
  obtain ⟨monotonicity, hmonotonicity, vectorLip, hvectorLip, spatialLip, hspatialLip,
    hcontinuous, _hzero, hmonotone, hlipschitz, hspatial⟩ :=
    exists_dirichlet_reflected_profile_bounds normal scale hscale matrix density prescribed
      ellipticity densityLower densityUpper matrixBound matrixLip densityLip prescribedLip viscosity
      hellipticity hdensityLower hdensityUpper hmatrixBound hmatrixLip hdensityLip hprescribedLip
      hviscosity hpositive hcoercive hentries hmatrix hmixed hdensityLowerAt hdensityUpperAt hdensity hprescribed
  exact exists_profile_dirichlet_C1_representative normal base hbase outerRadius radius hradius hradii
    scale hscale matrix density prescribed viscosity hpositive monotonicity vectorLip spatialLip
    hmonotonicity hvectorLip hspatialLip hcontinuous hmonotone hlipschitz hspatial
    graph hgraph forcing sourceBound hsourceBound hforcing hequation

end

end JSPPenrose.CoupledWarp
