module

public import JSPPenrose.ProfileFirstJetHolder
public import JSPPenrose.CoupledUpperFluxSmooth
public import JSPPenrose.WithinGradientFirstJet
public import JSPPenrose.UpperJointFluxFields

/-! The actual upper profile derivative depends on the two first jets, including at the face. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology NNReal RealInnerProductSpace Matrix.Norms.Elementwise
open FiniteJetCalculus VectorWeakChain NeumannReflection

def profileUpperUniversalFlux (scale : ℝ) (hscale : 0 < scale)
    (matrix : TensorField) (density : SpatialPoint → ℝ) (viscosity : ℝ)
    (state : ProfileFluxState) : SpatialPoint :=
  (density state.1 * (rawCoordinateFluxWeight scale hscale (matrix state.1) state.2.1 state.2.2 + viscosity)) •
    Elliptic.matrixCLM (matrix state.1) state.2.2

theorem profileUpperUniversalFlux_contDiffWithinAt
    (normal : SpatialIndex) (scale : ℝ) (hscale : 0 < scale)
    (matrix : TensorField) (density : SpatialPoint → ℝ) (viscosity : ℝ)
    {point : SpatialPoint} (hpoint : point ∈ closedUpperHalfSpace normal)
    (hmatrix : ContDiffWithinAt ℝ ∞ matrix (closedUpperHalfSpace normal) point)
    (hdensity : ContDiffWithinAt ℝ ∞ density (closedUpperHalfSpace normal) point)
    (hpositive : ∀ᶠ other in 𝓝[closedUpperHalfSpace normal] point, (matrix other).PosDef)
    (value : ℝ) (slope : SpatialPoint) :
    ContDiffWithinAt ℝ ∞ (profileUpperUniversalFlux scale hscale matrix density viscosity)
      (closedUpperHalfSpace normal ×ˢ univ) (point, (value, slope)) := by
  let domain := closedUpperHalfSpace normal ×ˢ (univ : Set (ℝ × SpatialPoint))
  let state : ProfileFluxState := (point, (value, slope))
  have hmatrixPair : ContDiffWithinAt ℝ ∞ (fun state : ProfileFluxState => matrix state.1) domain state :=
    hmatrix.comp state contDiffWithinAt_fst (fun _ hp => hp.1)
  have hdensityPair : ContDiffWithinAt ℝ ∞ (fun state : ProfileFluxState => density state.1) domain state :=
    hdensity.comp state contDiffWithinAt_fst (fun _ hp => hp.1)
  have hvalue : ContDiffWithinAt ℝ ∞ (fun state : ProfileFluxState => state.2.1) domain state :=
    contDiffWithinAt_snd.fst
  have hslope : ContDiffWithinAt ℝ ∞ (fun state : ProfileFluxState => state.2.2) domain state :=
    contDiffWithinAt_snd.snd
  have hnearPositive : ∀ᶠ state : ProfileFluxState in 𝓝[domain] state, (matrix state.1).PosDef :=
    ((show ContinuousWithinAt Prod.fst domain state from continuousWithinAt_fst).tendsto_nhdsWithin (show MapsTo Prod.fst domain (closedUpperHalfSpace normal) from fun _ hp => hp.1)).eventually hpositive
  have hnonnegative : ∀ᶠ state : ProfileFluxState in 𝓝[domain] state,
      0 ≤ inner ℝ state.2.2 (Elliptic.matrixCLM (matrix state.1) state.2.2) := by
    filter_upwards [hnearPositive] with other hp
    rw [← positiveMatrixFrame_norm_sq (matrix other.1) hp.posSemidef]
    positivity
  have hweight := rawCoordinateFluxWeight_contDiffWithinAt scale hscale
    (fun state : ProfileFluxState => matrix state.1) (fun state => state.2.1) (fun state => state.2.2)
    (show state ∈ domain from ⟨hpoint, mem_univ _⟩) hmatrixPair hvalue hslope hnonnegative
  let matrixMap : CovariantTensor →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.toContinuousLinearMap
  have haction : ContDiffWithinAt ℝ ∞
      (fun state : ProfileFluxState => Elliptic.matrixCLM (matrix state.1) state.2.2) domain state :=
    (matrixMap.contDiff.contDiffAt.comp_contDiffWithinAt state hmatrixPair).clm_apply hslope
  exact (hdensityPair.mul (hweight.add contDiffWithinAt_const)).smul haction

def profileWithinCoefficientJetFormula (normal : SpatialIndex) (scale : ℝ) (hscale : 0 < scale)
    (matrix tensor : TensorField) (density : SpatialPoint → ℝ)
    (viscosity capillarity : ℝ) (jet : ProfileJointJet) :
    (SpatialPoint →L[ℝ] SpatialPoint) × (SpatialIndex → SpatialPoint) :=
  let point := jet.1.1.1
  let value := jet.1.1.2
  let slope := firstJetGradient jet.2
  let derivative := (fderivWithin ℝ (profileUpperUniversalFlux scale hscale matrix density viscosity)
    (closedUpperHalfSpace normal ×ˢ univ) (point, (value, slope))).comp (profileFirstJetLift jet.1)
  let source := density point * rawCoordinateSource scale hscale (matrix point) (tensor point)
    value (firstJetGradient jet.1) slope - capillarity * density point * jet.2.1.2
  (derivative.comp (ContinuousLinearMap.inr ℝ SpatialPoint SpatialPoint),
    fun direction => derivative (spatialDirection direction, 0) + source • spatialDirection direction)

theorem profileWithinCoefficientJetFormula_contDiffWithinAt
    (normal : SpatialIndex) (scale : ℝ) (hscale : 0 < scale)
    (matrix tensor : TensorField) (density : SpatialPoint → ℝ)
    (viscosity capillarity : ℝ) (jet : ProfileJointJet)
    (hpoint : jet.1.1.1 ∈ closedUpperHalfSpace normal)
    (hmatrix : ContDiffWithinAt ℝ ∞ matrix (closedUpperHalfSpace normal) jet.1.1.1)
    (htensor : ContDiffWithinAt ℝ ∞ tensor (closedUpperHalfSpace normal) jet.1.1.1)
    (hdensity : ContDiffWithinAt ℝ ∞ density (closedUpperHalfSpace normal) jet.1.1.1)
    (hpositive : ∀ᶠ point in 𝓝[closedUpperHalfSpace normal] jet.1.1.1, (matrix point).PosDef) :
    ContDiffWithinAt ℝ ∞
      (profileWithinCoefficientJetFormula normal scale hscale matrix tensor density viscosity capillarity)
      (jetDomain 1 (closedUpperHalfSpace normal) ×ˢ univ) jet := by
  let half := closedUpperHalfSpace normal
  let domain := jetDomain 1 half ×ˢ (univ : Set (Jet 1))
  let target := half ×ˢ (univ : Set (ℝ × SpatialPoint))
  have hposition : ContDiffWithinAt ℝ ∞ (fun value : ProfileJointJet => value.1.1.1) domain jet :=
    contDiffWithinAt_fst.fst.fst
  have hvalue : ContDiffWithinAt ℝ ∞ (fun value : ProfileJointJet => value.1.1.2) domain jet :=
    contDiffWithinAt_fst.fst.snd
  have hscalar : ContDiffWithinAt ℝ ∞ (fun value : ProfileJointJet => value.2.1.2) domain jet :=
    contDiffWithinAt_snd.fst.snd
  have hprescribedGradient : ContDiffWithinAt ℝ ∞
      (fun value : ProfileJointJet => firstJetGradient value.1) domain jet :=
    firstJetGradient_contDiff.contDiffAt.comp_contDiffWithinAt jet contDiffWithinAt_fst
  have hslope : ContDiffWithinAt ℝ ∞
      (fun value : ProfileJointJet => firstJetGradient value.2) domain jet :=
    firstJetGradient_contDiff.contDiffAt.comp_contDiffWithinAt jet contDiffWithinAt_snd
  have hargument := hposition.prodMk (hvalue.prodMk hslope)
  have hmaps : MapsTo (fun value : ProfileJointJet =>
      (value.1.1.1, (value.1.1.2, firstJetGradient value.2))) domain target :=
    fun _ hp => ⟨hp.1, mem_univ _⟩
  have huniversal := profileUpperUniversalFlux_contDiffWithinAt normal scale hscale matrix density viscosity
    hpoint hmatrix hdensity hpositive jet.1.1.2 (firstJetGradient jet.2)
  have hderivative := (huniversal.fderivWithin_right
    ((uniqueDiffOn_closedUpperHalfSpace normal).prod uniqueDiffOn_univ)
    (m := ∞) (by simp) ⟨hpoint, mem_univ _⟩).comp jet hargument hmaps
  have hlift := profileFirstJetLift_contDiff.contDiffAt.comp_contDiffWithinAt jet (contDiffWithinAt_fst (s := domain))
  have hfullDerivative := hderivative.clm_comp hlift
  have hmatrixJet := hmatrix.comp jet hposition (fun _ hp => hp.1)
  have htensorJet := htensor.comp jet hposition (fun _ hp => hp.1)
  have hdensityJet := hdensity.comp jet hposition (fun _ hp => hp.1)
  have hnearPositive : ∀ᶠ value : ProfileJointJet in 𝓝[domain] jet, (matrix value.1.1.1).PosDef :=
    (hposition.continuousWithinAt.tendsto_nhdsWithin (fun _ hp => hp.1)).eventually hpositive
  have hnonnegative : ∀ᶠ value : ProfileJointJet in 𝓝[domain] jet,
      0 ≤ inner ℝ (firstJetGradient value.2)
        (Elliptic.matrixCLM (matrix value.1.1.1) (firstJetGradient value.2)) := by
    filter_upwards [hnearPositive] with value hp
    rw [← positiveMatrixFrame_norm_sq _ hp.posSemidef]
    positivity
  have hsource := rawCoordinateSource_contDiffWithinAt scale hscale
    (fun value : ProfileJointJet => matrix value.1.1.1) (fun value => tensor value.1.1.1)
    (fun value => value.1.1.2) (fun value => firstJetGradient value.1) (fun value => firstJetGradient value.2)
    (show jet ∈ domain from ⟨hpoint, mem_univ _⟩)
    hmatrixJet htensorJet hvalue hprescribedGradient hslope hnonnegative
  have hfullSource := (hdensityJet.mul hsource).sub
    (((contDiffWithinAt_const (c := capillarity)).mul hdensityJet).mul hscalar)
  have hprincipal := hfullDerivative.clm_comp
    (contDiffWithinAt_const (c := ContinuousLinearMap.inr ℝ SpatialPoint SpatialPoint))
  have hforcing (direction : SpatialIndex) : ContDiffWithinAt ℝ ∞
      (fun value : ProfileJointJet =>
        ((fderivWithin ℝ (profileUpperUniversalFlux scale hscale matrix density viscosity) target
          (value.1.1.1, (value.1.1.2, firstJetGradient value.2))).comp (profileFirstJetLift value.1))
            (spatialDirection direction, 0) +
          (density value.1.1.1 * rawCoordinateSource scale hscale (matrix value.1.1.1) (tensor value.1.1.1)
            value.1.1.2 (firstJetGradient value.1) (firstJetGradient value.2) -
              capillarity * density value.1.1.1 * value.2.1.2) • spatialDirection direction)
      domain jet :=
    (hfullDerivative.clm_apply contDiffWithinAt_const).add
      (hfullSource.smul_const (spatialDirection direction))
  exact hprincipal.prodMk (contDiffWithinAt_pi.mpr hforcing)


theorem profilePrescribedLift_hasFDerivWithinAt
    (normal : SpatialIndex) (prescribed : SpatialPoint → ℝ)
    {pair : SpatialPoint × SpatialPoint}
    (hprescribed : DifferentiableWithinAt ℝ prescribed (closedUpperHalfSpace normal) pair.1) :
    HasFDerivWithinAt (profilePrescribedLift prescribed)
      (profileFirstJetLift (withinJetOf normal 1 prescribed pair.1))
      (closedUpperHalfSpace normal ×ˢ univ) pair := by
  have hcomponent := hprescribed.hasFDerivWithinAt.comp pair
    (hasFDerivWithinAt_fst (𝕜 := ℝ)) (show MapsTo (Prod.fst : SpatialPoint × SpatialPoint → SpatialPoint) (closedUpperHalfSpace normal ×ˢ univ) (closedUpperHalfSpace normal) from fun other hother => hother.1)
  simpa only [profilePrescribedLift, profileFirstJetLift,
    firstJetGradient_withinJetOf, toDual_gradientWithin] using!
      (hasFDerivWithinAt_fst (𝕜 := ℝ)).prodMk
        (hcomponent.prodMk (hasFDerivWithinAt_snd (𝕜 := ℝ)))

theorem fderivWithin_metricViscousProfileFlux
    (normal : SpatialIndex) (scale : ℝ) (hscale : 0 < scale)
    (matrix : TensorField) (density prescribed : SpatialPoint → ℝ) (viscosity : ℝ)
    {pair : SpatialPoint × SpatialPoint} (hpoint : pair.1 ∈ closedUpperHalfSpace normal)
    (hmatrix : ContDiffWithinAt ℝ ∞ matrix (closedUpperHalfSpace normal) pair.1)
    (hdensity : ContDiffWithinAt ℝ ∞ density (closedUpperHalfSpace normal) pair.1)
    (hprescribed : ContDiffWithinAt ℝ 1 prescribed (closedUpperHalfSpace normal) pair.1)
    (hpositive : ∀ᶠ other in 𝓝[closedUpperHalfSpace normal] pair.1, (matrix other).PosDef) :
    fderivWithin ℝ
      (fun pair : SpatialPoint × SpatialPoint => metricViscousProfileFlux scale hscale
        (fun other => positiveMatrixFrame (matrix other)) density prescribed viscosity pair.1 pair.2)
      (closedUpperHalfSpace normal ×ˢ univ) pair =
      (fderivWithin ℝ (profileUpperUniversalFlux scale hscale matrix density viscosity)
        (closedUpperHalfSpace normal ×ˢ univ) (profilePrescribedLift prescribed pair)).comp
          (profileFirstJetLift (withinJetOf normal 1 prescribed pair.1)) := by
  let domain := closedUpperHalfSpace normal ×ˢ (univ : Set SpatialPoint)
  let target := closedUpperHalfSpace normal ×ˢ (univ : Set (ℝ × SpatialPoint))
  have hnearPositive : ∀ᶠ other : SpatialPoint × SpatialPoint in 𝓝[domain] pair,
      (matrix other.1).PosDef :=
    ((show ContinuousWithinAt Prod.fst domain pair from continuousWithinAt_fst).tendsto_nhdsWithin (show MapsTo Prod.fst domain (closedUpperHalfSpace normal) from fun _ hp => hp.1)).eventually hpositive
  have hequal :
      (fun pair : SpatialPoint × SpatialPoint => metricViscousProfileFlux scale hscale
        (fun other => positiveMatrixFrame (matrix other)) density prescribed viscosity pair.1 pair.2)
        =ᶠ[𝓝[domain] pair] profileUpperUniversalFlux scale hscale matrix density viscosity ∘
          profilePrescribedLift prescribed := by
    filter_upwards [hnearPositive] with other hp
    simpa only [profileUpperUniversalFlux, profilePrescribedLift, Function.comp_apply, smul_smul] using!
      positiveMatrix_viscous_flux_eq scale hscale matrix density prescribed viscosity other.1 other.2 hp
  have hlift := profilePrescribedLift_hasFDerivWithinAt normal prescribed
    (pair := pair) (hprescribed.differentiableWithinAt one_ne_zero)
  have huniversal := profileUpperUniversalFlux_contDiffWithinAt normal scale hscale matrix density viscosity
    hpoint hmatrix hdensity hpositive (prescribed pair.1) pair.2
  have hchain := (huniversal.differentiableWithinAt (by simp : (∞ : ℕ∞ω) ≠ 0)).hasFDerivWithinAt.comp
    pair hlift (show MapsTo (profilePrescribedLift prescribed) domain target from fun other hp => ⟨hp.1, mem_univ _⟩)
  rw [hequal.fderivWithin_eq_of_mem ⟨hpoint, mem_univ _⟩]
  exact hchain.fderivWithin
    (((uniqueDiffOn_closedUpperHalfSpace normal).prod uniqueDiffOn_univ) pair ⟨hpoint, mem_univ _⟩)

theorem profileWithinCoefficientJetFormula_actual
    (normal : SpatialIndex) (scale : ℝ) (hscale : 0 < scale)
    (matrix tensor : TensorField) (density prescribed scalar : SpatialPoint → ℝ)
    (viscosity capillarity : ℝ) {point : SpatialPoint} (hpoint : point ∈ closedUpperHalfSpace normal)
    (hmatrix : ContDiffWithinAt ℝ ∞ matrix (closedUpperHalfSpace normal) point)
    (hdensity : ContDiffWithinAt ℝ ∞ density (closedUpperHalfSpace normal) point)
    (hprescribed : ContDiffWithinAt ℝ 1 prescribed (closedUpperHalfSpace normal) point)
    (hscalar : DifferentiableAt ℝ scalar point)
    (hpositive : ∀ᶠ other in 𝓝[closedUpperHalfSpace normal] point, (matrix other).PosDef) :
    profileWithinCoefficientJetFormula normal scale hscale matrix tensor density viscosity capillarity
      (withinJetOf normal 1 prescribed point, withinJetOf normal 1 scalar point) =
      (upperJointFluxPrincipal normal
        (fun pair : SpatialPoint × SpatialPoint => metricViscousProfileFlux scale hscale
          (fun other => positiveMatrixFrame (matrix other)) density prescribed viscosity pair.1 pair.2)
        scalar point,
        fun direction => upperJointFluxSpatial normal
          (fun pair : SpatialPoint × SpatialPoint => metricViscousProfileFlux scale hscale
            (fun other => positiveMatrixFrame (matrix other)) density prescribed viscosity pair.1 pair.2)
          scalar direction point +
          (metricProfileSource scale hscale (fun other => positiveMatrixFrame (matrix other)) density prescribed
            (fun other => CoordinateInitialData.matrixForm (tensor other))
            (gradientWithin prescribed (closedUpperHalfSpace normal)) point (gradient scalar point) -
              capillarity * density point * scalar point) • spatialDirection direction) := by
  have hslope := firstJetGradient_withinJetOf_eq_gradient normal scalar hpoint hscalar
  have hsource := frame_raw_source scale hscale (matrix point) (tensor point)
    (hpositive.self_of_nhdsWithin hpoint) (density point) (prescribed point)
    (gradientWithin prescribed (closedUpperHalfSpace normal) point) (gradient scalar point)
  have hderivative := fderivWithin_metricViscousProfileFlux normal scale hscale matrix density prescribed viscosity
    (pair := (point, gradient scalar point)) hpoint hmatrix hdensity hprescribed hpositive
  change _ = (_, fun direction => _ +
    (metricProfileSource scale hscale (fun _ : Unit => positiveMatrixFrame (matrix point))
      (fun _ => density point) (fun _ => prescribed point)
      (fun _ => CoordinateInitialData.matrixForm (tensor point))
      (fun _ => gradientWithin prescribed (closedUpperHalfSpace normal) point)
      () (gradient scalar point) - capillarity * density point * scalar point) • spatialDirection direction)
  rw [hsource]
  dsimp only [profileWithinCoefficientJetFormula]
  rw [hslope]
  simp only [firstJetGradient_withinJetOf]
  simp only [upperJointFluxPrincipal, upperJointFluxSpatial, hderivative, profilePrescribedLift,
    withinJetOf]


theorem metricViscousProfileFlux_contDiffWithinAt_one
    (normal : SpatialIndex) (scale : ℝ) (hscale : 0 < scale)
    (matrix : TensorField) (density prescribed : SpatialPoint → ℝ) (viscosity : ℝ)
    {point : SpatialPoint} (hpoint : point ∈ closedUpperHalfSpace normal)
    (hmatrix : ContDiffWithinAt ℝ ∞ matrix (closedUpperHalfSpace normal) point)
    (hdensity : ContDiffWithinAt ℝ ∞ density (closedUpperHalfSpace normal) point)
    (hprescribed : ContDiffWithinAt ℝ 1 prescribed (closedUpperHalfSpace normal) point)
    (hpositive : ∀ᶠ other in 𝓝[closedUpperHalfSpace normal] point, (matrix other).PosDef)
    (slope : SpatialPoint) :
    ContDiffWithinAt ℝ 1
      (fun pair : SpatialPoint × SpatialPoint => metricViscousProfileFlux scale hscale
        (fun other => positiveMatrixFrame (matrix other)) density prescribed viscosity pair.1 pair.2)
      (closedUpperHalfSpace normal ×ˢ univ) (point, slope) := by
  let domain := closedUpperHalfSpace normal ×ˢ (univ : Set SpatialPoint)
  have hprescribedPair : ContDiffWithinAt ℝ 1
      (fun pair : SpatialPoint × SpatialPoint => prescribed pair.1) domain (point, slope) :=
    hprescribed.comp (point, slope) contDiffWithinAt_fst (fun _ hp => hp.1)
  have hlift : ContDiffWithinAt ℝ 1 (profilePrescribedLift prescribed) domain (point, slope) :=
    contDiffWithinAt_fst.prodMk (hprescribedPair.prodMk contDiffWithinAt_snd)
  have huniversal := profileUpperUniversalFlux_contDiffWithinAt normal scale hscale matrix density viscosity
    hpoint hmatrix hdensity hpositive (prescribed point) slope
  have hcomposition := (huniversal.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp
    (point, slope) hlift (show MapsTo (profilePrescribedLift prescribed) domain (closedUpperHalfSpace normal ×ˢ univ) from fun _ hp => ⟨hp.1, mem_univ _⟩)
  have hnearPositive : ∀ᶠ pair : SpatialPoint × SpatialPoint in 𝓝[domain] (point, slope),
      (matrix pair.1).PosDef :=
    ((show ContinuousWithinAt Prod.fst domain (point, slope) from continuousWithinAt_fst).tendsto_nhdsWithin (show MapsTo Prod.fst domain (closedUpperHalfSpace normal) from fun _ hp => hp.1)).eventually hpositive
  apply hcomposition.congr_of_eventuallyEq_of_mem (s := domain) ?_ ⟨hpoint, mem_univ _⟩
  filter_upwards [hnearPositive] with pair hp
  simpa only [profileUpperUniversalFlux, profilePrescribedLift, Function.comp_apply, smul_smul] using!
    positiveMatrix_viscous_flux_eq scale hscale matrix density prescribed viscosity pair.1 pair.2 hp

end

end JSPPenrose.CoupledWarp
