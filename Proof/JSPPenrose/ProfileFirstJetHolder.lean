module

public import JSPPenrose.C1ProfileJointFlux
public import JSPPenrose.FiniteJetHolder

/-! Actual first-jet formulas for the linearized zero-viscosity profile equation. -/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open FiniteJetCalculus VectorWeakChain

theorem exists_common_gradient_holder_ball
    (prescribed scalar : SpatialPoint → ℝ) (region : Set SpatialPoint)
    (hregion : IsOpen region) (center : SpatialPoint) (hcenter : center ∈ region)
    (outerRadius : ℝ) (houter : 0 < outerRadius)
    (prescribedConstant scalarConstant prescribedExponent scalarExponent : ℝ≥0)
    (hprescribedExponent : 0 < prescribedExponent) (hscalarExponent : 0 < scalarExponent)
    (hprescribedHolder : HolderOnWith prescribedConstant prescribedExponent (gradient prescribed) region)
    (hscalarHolder : HolderOnWith scalarConstant scalarExponent (gradient scalar) region) :
    ∃ radius > (0 : ℝ), radius < outerRadius ∧ closedBall center radius ⊆ region ∧
      ∃ exponent : ℝ≥0, 0 < exponent ∧ exponent ≤ 1 ∧
        HolderOnWith prescribedConstant exponent (gradient prescribed) (closedBall center radius) ∧
        HolderOnWith scalarConstant exponent (gradient scalar) (closedBall center radius) := by
  obtain ⟨delta, hdelta, hdeltaSubset⟩ := Metric.mem_nhds_iff.mp (hregion.mem_nhds hcenter)
  let radius := min (delta / 2) (min (outerRadius / 2) (1 / 2))
  have hradius : 0 < radius := lt_min (half_pos hdelta) (lt_min (half_pos houter) (by norm_num))
  have hradiusDelta : radius < delta := (min_le_left _ _).trans_lt (half_lt_self hdelta)
  have hradiusOuter : radius < outerRadius :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self houter)
  have hradiusHalf : radius ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hinside : closedBall center radius ⊆ region :=
    fun point hpoint => hdeltaSubset (closedBall_subset_ball hradiusDelta hpoint)
  have hdiameter : ∀ first ∈ closedBall center radius, ∀ second ∈ closedBall center radius,
      edist first second ≤ (1 : ℝ≥0∞) := by
    intro first hfirst second hsecond
    have htriangle := dist_triangle first center second
    have hfirstBound := mem_closedBall.mp hfirst
    have hsecondBound := mem_closedBall.mp hsecond
    rw [dist_comm center second] at htriangle
    have hdistance : dist first second ≤ 1 := by linarith
    simpa only [edist_dist, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hdistance
  let exponent := min prescribedExponent (min scalarExponent 1)
  have hexponent : 0 < exponent := lt_min hprescribedExponent (lt_min hscalarExponent zero_lt_one)
  have hexponentPrescribed : exponent ≤ prescribedExponent := min_le_left _ _
  have hexponentScalar : exponent ≤ scalarExponent := (min_le_right _ _).trans (min_le_left _ _)
  have hexponentOne : exponent ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨radius, hradius, hradiusOuter, hinside, exponent, hexponent, hexponentOne, ?_, ?_⟩
  · simpa only [NNReal.one_rpow, mul_one] using
      HolderOnWith.of_le hdiameter (hprescribedHolder.mono hinside) hexponentPrescribed
  · simpa only [NNReal.one_rpow, mul_one] using
      HolderOnWith.of_le hdiameter (hscalarHolder.mono hinside) hexponentScalar

abbrev ProfileJointJet := Jet 1 × Jet 1

def profileCoefficientJetFormula (scale : ℝ) (hscale : 0 < scale)
    (matrix tensor : SpatialPoint → CovariantTensor) (density : SpatialPoint → ℝ)
    (capillarity : ℝ) (jet : ProfileJointJet) :
    (SpatialPoint →L[ℝ] SpatialPoint) × (SpatialIndex → SpatialPoint) :=
  let point := jet.1.1.1
  let prescribed := jet.1.1.2
  let slope := firstJetGradient jet.2
  let derivative := (fderiv ℝ (profileUniversalFlux scale hscale matrix density)
    (point, (prescribed, slope))).comp (profileFirstJetLift jet.1)
  let source := density point * rawCoordinateSource scale hscale (matrix point) (tensor point)
    prescribed (firstJetGradient jet.1) slope - capillarity * density point * jet.2.1.2
  (derivative.comp (ContinuousLinearMap.inr ℝ SpatialPoint SpatialPoint),
    fun direction => -(derivative (spatialDirection direction, 0) + source • spatialDirection direction))

theorem profileCoefficientJetFormula_contDiffOn (scale : ℝ) (hscale : 0 < scale)
    (matrix tensor : SpatialPoint → CovariantTensor) (density : SpatialPoint → ℝ)
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (hmatrix : ContDiffOn ℝ ∞ matrix region) (htensor : ContDiffOn ℝ ∞ tensor region)
    (hdensity : ContDiffOn ℝ ∞ density region)
    (hpositive : ∀ point ∈ region, (matrix point).PosDef) (capillarity : ℝ) :
    ContDiffOn ℝ ∞ (profileCoefficientJetFormula scale hscale matrix tensor density capillarity)
      (jetDomain 1 region ×ˢ (univ : Set (Jet 1))) := by
  intro jet hjet
  have hpoint : jet.1.1.1 ∈ region := hjet.1
  have hposition : ContDiffAt ℝ ∞ (fun jet : ProfileJointJet => jet.1.1.1) jet :=
    contDiffAt_fst.fst.fst
  have hprescribed : ContDiffAt ℝ ∞ (fun jet : ProfileJointJet => jet.1.1.2) jet :=
    contDiffAt_fst.fst.snd
  have hvalue : ContDiffAt ℝ ∞ (fun jet : ProfileJointJet => jet.2.1.2) jet := contDiffAt_snd.fst.snd
  have hprescribedGradient : ContDiffAt ℝ ∞ (fun jet : ProfileJointJet => firstJetGradient jet.1) jet :=
    firstJetGradient_contDiff.contDiffAt.comp jet contDiffAt_fst
  have hslope : ContDiffAt ℝ ∞ (fun jet : ProfileJointJet => firstJetGradient jet.2) jet :=
    firstJetGradient_contDiff.contDiffAt.comp jet contDiffAt_snd
  have hargument := hposition.prodMk (hprescribed.prodMk hslope)
  have huniversal : ContDiffAt ℝ ∞ (profileUniversalFlux scale hscale matrix density)
      (jet.1.1.1, (jet.1.1.2, firstJetGradient jet.2)) :=
    (profileUniversalFlux_contDiffOn scale hscale matrix density region hregion
      hmatrix hdensity hpositive).contDiffAt
        ((hregion.prod isOpen_univ).mem_nhds ⟨hpoint, mem_univ _⟩)
  have hderivative := (huniversal.fderiv_right (m := ∞) (by simp)).comp jet hargument
  have hlift := profileFirstJetLift_contDiff.contDiffAt.comp jet contDiffAt_fst
  have hfullDerivative := hderivative.clm_comp hlift
  have hmatrixAt := ((hmatrix _ hpoint).contDiffAt (hregion.mem_nhds hpoint)).comp jet hposition
  have htensorAt := ((htensor _ hpoint).contDiffAt (hregion.mem_nhds hpoint)).comp jet hposition
  have hdensityAt := ((hdensity _ hpoint).contDiffAt (hregion.mem_nhds hpoint)).comp jet hposition
  have hnear : ∀ᶠ other : ProfileJointJet in 𝓝 jet, other.1.1.1 ∈ region :=
    hposition.continuousAt.preimage_mem_nhds (hregion.mem_nhds hpoint)
  have hnonnegative : ∀ᶠ other : ProfileJointJet in 𝓝 jet,
      0 ≤ inner ℝ (firstJetGradient other.2)
        (Elliptic.matrixCLM (matrix other.1.1.1) (firstJetGradient other.2)) := by
    filter_upwards [hnear] with other hother
    rw [← positiveMatrixFrame_norm_sq _ (hpositive _ hother).posSemidef]
    positivity
  have hsource := rawCoordinateSource_contDiffAt scale hscale
    (fun jet : ProfileJointJet => matrix jet.1.1.1) (fun jet => tensor jet.1.1.1)
    (fun jet => jet.1.1.2) (fun jet => firstJetGradient jet.1) (fun jet => firstJetGradient jet.2)
    hmatrixAt htensorAt hprescribed hprescribedGradient hslope hnonnegative
  have hfullSource := (hdensityAt.mul hsource).sub
    (((contDiffAt_const (c := capillarity)).mul hdensityAt).mul hvalue)
  have hprincipal := hfullDerivative.clm_comp
    (contDiffAt_const (c := ContinuousLinearMap.inr ℝ SpatialPoint SpatialPoint))
  have hforcing : ∀ direction : SpatialIndex, ContDiffAt ℝ ∞
      (fun jet : ProfileJointJet =>
        -(((fderiv ℝ (profileUniversalFlux scale hscale matrix density)
          (jet.1.1.1, (jet.1.1.2, firstJetGradient jet.2))).comp (profileFirstJetLift jet.1))
            (spatialDirection direction, 0) +
          (density jet.1.1.1 * rawCoordinateSource scale hscale (matrix jet.1.1.1) (tensor jet.1.1.1)
            jet.1.1.2 (firstJetGradient jet.1) (firstJetGradient jet.2) -
              capillarity * density jet.1.1.1 * jet.2.1.2) • spatialDirection direction)) jet :=
    fun direction => ((hfullDerivative.clm_apply contDiffAt_const).add
      (hfullSource.smul_const (spatialDirection direction))).neg
  exact (hprincipal.prodMk (contDiffAt_pi.mpr hforcing)).contDiffWithinAt

theorem profileCoefficientJetFormula_actual (scale : ℝ) (hscale : 0 < scale)
    (matrix tensor : SpatialPoint → CovariantTensor) (density prescribed scalar : SpatialPoint → ℝ)
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (hmatrix : ContDiffOn ℝ ∞ matrix region) (hdensity : ContDiffOn ℝ ∞ density region)
    (hprescribed : ContDiffOn ℝ 1 prescribed region)
    (hpositive : ∀ point ∈ region, (matrix point).PosDef) (capillarity : ℝ)
    {point : SpatialPoint} (hpoint : point ∈ region) :
    profileCoefficientJetFormula scale hscale matrix tensor density capillarity
      (jetOf 1 prescribed point, jetOf 1 scalar point) =
      (jointFluxPrincipal (fun pair => metricProfileFlux scale hscale
          (fun point => positiveMatrixFrame (matrix point)) density prescribed pair.1 pair.2) scalar point,
        fun direction => -(jointFluxSpatial (fun pair => metricProfileFlux scale hscale
          (fun point => positiveMatrixFrame (matrix point)) density prescribed pair.1 pair.2) scalar direction point +
          (metricProfileSource scale hscale (fun point => positiveMatrixFrame (matrix point)) density prescribed
            (fun point => CoordinateInitialData.matrixForm (tensor point)) (gradient prescribed)
            point (gradient scalar point) - capillarity * density point * scalar point) • spatialDirection direction)) := by
  have hsource := frame_raw_source scale hscale (matrix point) (tensor point) (hpositive point hpoint)
    (density point) (prescribed point) (gradient prescribed point) (gradient scalar point)
  have hderivative := fderiv_metricProfileFlux scale hscale matrix density prescribed region hregion
    hmatrix hdensity hprescribed hpositive (pair := (point, gradient scalar point)) hpoint
  change _ = (_, fun direction => -(_ +
    (metricProfileSource scale hscale (fun _ : Unit => positiveMatrixFrame (matrix point))
      (fun _ => density point) (fun _ => prescribed point)
      (fun _ => CoordinateInitialData.matrixForm (tensor point)) (fun _ => gradient prescribed point)
      () (gradient scalar point) - capillarity * density point * scalar point) • spatialDirection direction))
  rw [hsource]
  simp only [profileCoefficientJetFormula, firstJetGradient_jetOf, jointFluxPrincipal,
    jointFluxSpatial, hderivative, profilePrescribedLift]
  rfl

theorem metricProfileSource_firstJet_continuousOn (scale : ℝ) (hscale : 0 < scale)
    (matrix tensor : SpatialPoint → CovariantTensor) (density prescribed scalar : SpatialPoint → ℝ)
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (hmatrix : ContDiffOn ℝ ∞ matrix region) (htensor : ContDiffOn ℝ ∞ tensor region)
    (hdensity : ContDiffOn ℝ ∞ density region)
    (hprescribed : ContDiffOn ℝ 1 prescribed region) (hscalar : ContDiffOn ℝ 1 scalar region)
    (hpositive : ∀ point ∈ region, (matrix point).PosDef) (capillarity : ℝ) :
    ContinuousOn (fun point => metricProfileSource scale hscale
      (fun point => positiveMatrixFrame (matrix point)) density prescribed
      (fun point => CoordinateInitialData.matrixForm (tensor point)) (gradient prescribed)
      point (gradient scalar point) - capillarity * density point * scalar point) region := by
  have hprescribedGradient : ContinuousOn (gradient prescribed) region :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (hprescribed.continuousOn_fderiv_of_isOpen hregion le_rfl)
  have hscalarGradient : ContinuousOn (gradient scalar) region :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (hscalar.continuousOn_fderiv_of_isOpen hregion le_rfl)
  have hframe : ContinuousOn (fun point => positiveMatrixFrame (matrix point)) region := by
    have hmatrixRestriction : Continuous (fun point : region => matrix point) := hmatrix.continuousOn.domRestrict
    have h := positiveMatrixFrame_continuous (fun point : region => matrix point) hmatrixRestriction
      (fun point => (hpositive point point.property).posSemidef)
    exact continuousOn_iff_continuous_domRestrict.mpr h
  have htensorField : ContinuousOn (fun point => CoordinateInitialData.matrixForm (tensor point)) region :=
    CoordinateInitialData.matrixForm_contDiff.continuous.comp_continuousOn htensor.continuousOn
  have hsource := metricProfileSource_continuous scale hscale
    (fun point : region => positiveMatrixFrame (matrix point)) hframe.domRestrict
    (fun point : region => density point) (fun point : region => prescribed point)
    hdensity.continuousOn.domRestrict hprescribed.continuousOn.domRestrict
    (fun point : region => CoordinateInitialData.matrixForm (tensor point)) htensorField.domRestrict
    (fun point : region => gradient prescribed point) hprescribedGradient.domRestrict
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (hsource.comp (continuous_id.prodMk hscalarGradient.domRestrict)).sub
    ((continuous_const.mul hdensity.continuousOn.domRestrict).mul hscalar.continuousOn.domRestrict)

theorem exists_profile_joint_flux_holder (scale : ℝ) (hscale : 0 < scale)
    (matrix tensor : SpatialPoint → CovariantTensor) (density prescribed scalar : SpatialPoint → ℝ)
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (hmatrix : ContDiffOn ℝ ∞ matrix region) (htensor : ContDiffOn ℝ ∞ tensor region)
    (hdensity : ContDiffOn ℝ ∞ density region)
    (hprescribed : ContDiffOn ℝ 1 prescribed region) (hscalar : ContDiffOn ℝ 1 scalar region)
    (hpositive : ∀ point ∈ region, (matrix point).PosDef)
    (prescribedConstant scalarConstant exponent : ℝ≥0)
    (hexponent : 0 < exponent) (hexponentOne : exponent ≤ 1)
    (hprescribedHolder : HolderOnWith prescribedConstant exponent (gradient prescribed) region)
    (hscalarHolder : HolderOnWith scalarConstant exponent (gradient scalar) region)
    (center : SpatialPoint) (hcenter : center ∈ region)
    (outerRadius : ℝ) (houter : 0 < outerRadius) (capillarity : ℝ) :
    ∃ radius > (0 : ℝ), radius < outerRadius ∧ closedBall center radius ⊆ region ∧
      ∃ constant : ℝ≥0,
        HolderOnWith constant exponent
          (jointFluxPrincipal (fun pair => metricProfileFlux scale hscale
            (fun point => positiveMatrixFrame (matrix point)) density prescribed pair.1 pair.2) scalar)
          (closedBall center radius) ∧
        ∀ direction : SpatialIndex, HolderOnWith constant exponent
          (fun point => -(jointFluxSpatial (fun pair => metricProfileFlux scale hscale
            (fun point => positiveMatrixFrame (matrix point)) density prescribed pair.1 pair.2) scalar direction point +
            (metricProfileSource scale hscale (fun point => positiveMatrixFrame (matrix point)) density prescribed
              (fun point => CoordinateInitialData.matrixForm (tensor point)) (gradient prescribed)
              point (gradient scalar point) - capillarity * density point * scalar point) • spatialDirection direction))
          (closedBall center radius) := by
  obtain ⟨firstRadius, hfirstRadius, hfirstOuter, hfirstInside, firstConstant, hfirstHolder⟩ :=
    exists_jet_holder_closedBall 0 prescribed center outerRadius houter region hregion hcenter
      hprescribed (fun _ => prescribedConstant) exponent hexponent hexponentOne
      (fun word => by simpa only [wordPartial_zero] using hprescribedHolder)
  obtain ⟨secondRadius, hsecondRadius, _hsecondOuter, hsecondInside, secondConstant, hsecondHolder⟩ :=
    exists_jet_holder_closedBall 0 scalar center firstRadius hfirstRadius region hregion hcenter
      hscalar (fun _ => scalarConstant) exponent hexponent hexponentOne
      (fun word => by simpa only [wordPartial_zero] using hscalarHolder)
  let jets := fun point => (jetOf 1 prescribed point, jetOf 1 scalar point)
  let formula := profileCoefficientJetFormula scale hscale matrix tensor density capillarity
  have hjetCenter : jets center ∈ jetDomain 1 region ×ˢ (univ : Set (Jet 1)) :=
    ⟨by simpa only [jets, jetDomain, Set.mem_preimage, basePoint_jetOf] using hcenter, mem_univ _⟩
  have hformulaAt := (profileCoefficientJetFormula_contDiffOn scale hscale matrix tensor density
    region hregion hmatrix htensor hdensity hpositive capillarity).contDiffAt
      (((jetDomain_isOpen 1 hregion).prod isOpen_univ).mem_nhds hjetCenter)
  obtain ⟨formulaConstant, neighborhood, hneighborhood, hformulaLipschitz⟩ :=
    (hformulaAt.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by norm_num)).exists_lipschitzOnWith
  have hpAt := hprescribed.contDiffAt (hregion.mem_nhds hcenter)
  have hsAt := hscalar.contDiffAt (hregion.mem_nhds hcenter)
  have hjetContinuous : ContinuousAt jets center :=
    ((jetOf_contDiffAt 1 0 prescribed center (by simpa using hpAt)).continuousAt).prodMk
      (jetOf_contDiffAt 1 0 scalar center (by simpa using hsAt)).continuousAt
  obtain ⟨delta, hdelta, hdeltaSubset⟩ := Metric.mem_nhds_iff.mp
    (hjetContinuous.preimage_mem_nhds hneighborhood)
  let radius := min (secondRadius / 2) (delta / 2)
  have hradius : 0 < radius := lt_min (half_pos hsecondRadius) (half_pos hdelta)
  have hradiusSecond : radius < secondRadius := (min_le_left _ _).trans_lt (half_lt_self hsecondRadius)
  have hradiusDelta : radius < delta := (min_le_right _ _).trans_lt (half_lt_self hdelta)
  have hsmallSecond : closedBall center radius ⊆ closedBall center secondRadius :=
    closedBall_subset_closedBall hradiusSecond.le
  have hsmallFirst : closedBall center radius ⊆ closedBall center firstRadius :=
    hsmallSecond.trans (closedBall_subset_closedBall _hsecondOuter.le)
  have hinside : closedBall center radius ⊆ region := hsmallSecond.trans hsecondInside
  have hmap (point : SpatialPoint) (hpoint : point ∈ closedBall center radius) : jets point ∈ neighborhood :=
    hdeltaSubset (closedBall_subset_ball hradiusDelta hpoint)
  let constant : ℝ := (formulaConstant : ℝ) * max (firstConstant : ℝ) (secondConstant : ℝ)
  have hconstant : 0 ≤ constant := mul_nonneg formulaConstant.coe_nonneg
    (le_trans firstConstant.coe_nonneg (le_max_left _ _))
  have hformulaHolder : ∀ first ∈ closedBall center radius, ∀ second ∈ closedBall center radius,
      dist (formula (jets first)) (formula (jets second)) ≤ constant * dist first second ^ (exponent : ℝ) := by
    intro first hfirst second hsecond
    have hjets : dist (jets first) (jets second) ≤
        max (firstConstant : ℝ) (secondConstant : ℝ) * dist first second ^ (exponent : ℝ) := by
      change dist ((jetOf 1 prescribed first, jetOf 1 scalar first) : ProfileJointJet)
        (jetOf 1 prescribed second, jetOf 1 scalar second) ≤ _
      rw [Prod.dist_eq]
      apply max_le
      · exact (hfirstHolder.dist_le (hsmallFirst hfirst) (hsmallFirst hsecond)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
      · exact (hsecondHolder.dist_le (hsmallSecond hfirst) (hsmallSecond hsecond)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
    exact ((hformulaLipschitz.dist_le_mul _ (hmap first hfirst) _ (hmap second hsecond)).trans
      (mul_le_mul_of_nonneg_left hjets formulaConstant.coe_nonneg)).trans_eq (by
        simp only [constant, mul_assoc])
  have hactual (point : SpatialPoint) (hpoint : point ∈ closedBall center radius) :=
    profileCoefficientJetFormula_actual scale hscale matrix tensor density prescribed scalar region hregion
      hmatrix hdensity hprescribed hpositive capillarity (hinside hpoint)
  refine ⟨radius, hradius, (hradiusSecond.trans _hsecondOuter).trans hfirstOuter, hinside,
    Real.toNNReal constant, ?_, fun direction => ?_⟩
  · apply CompactFlatHessian.holderOnWith_of_real_distance_bound constant hconstant exponent
    intro first hfirst second hsecond
    have hprojection : dist (formula (jets first)).1 (formula (jets second)).1 ≤
        dist (formula (jets first)) (formula (jets second)) := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    have hfirstEq := congrArg Prod.fst (hactual first hfirst)
    have hsecondEq := congrArg Prod.fst (hactual second hsecond)
    rw [hfirstEq, hsecondEq] at hprojection
    exact hprojection.trans (hformulaHolder first hfirst second hsecond)
  · apply CompactFlatHessian.holderOnWith_of_real_distance_bound constant hconstant exponent
    intro first hfirst second hsecond
    have hprojection := (dist_le_pi_dist (formula (jets first)).2 (formula (jets second)).2 direction).trans
      (show dist (formula (jets first)).2 (formula (jets second)).2 ≤
          dist (formula (jets first)) (formula (jets second)) by rw [Prod.dist_eq]; exact le_max_right _ _)
    have hfirstEq := congrArg (fun value => value.2 direction) (hactual first hfirst)
    have hsecondEq := congrArg (fun value => value.2 direction) (hactual second hsecond)
    rw [hfirstEq, hsecondEq] at hprojection
    exact hprojection.trans (hformulaHolder first hfirst second hsecond)

end

end JSPPenrose.CoupledWarp
