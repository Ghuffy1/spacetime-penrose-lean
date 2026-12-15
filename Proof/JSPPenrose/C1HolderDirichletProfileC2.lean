module

public import JSPPenrose.UpperProfileFirstJetHolder
public import JSPPenrose.ZeroDirichletC1HolderC2
public import JSPPenrose.FiniteGradientHolder
public import JSPPenrose.ZeroDirichletProfileWeakHessian

/-! A C1 prescribed field with Holder derivative gives C2 for the retained Dirichlet witness. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section
set_option maxHeartbeats 1300000

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open NeumannReflection NonlinearEvans VectorWeakChain ViscousJangReflection

theorem upperProfileSource_continuousOn_of_C1
    (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (scale : ℝ) (hscale : 0 < scale) (matrix tensor : TensorField)
    (density prescribed scalar : SpatialPoint → ℝ) (capillarity : ℝ)
    (hmatrix : ContinuousOn matrix (ball base radius ∩ closedUpperHalfSpace normal))
    (htensor : ContinuousOn tensor (ball base radius ∩ closedUpperHalfSpace normal))
    (hdensity : ContinuousOn density (ball base radius ∩ closedUpperHalfSpace normal))
    (hprescribed : ∀ point ∈ ball base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 prescribed (closedUpperHalfSpace normal) point)
    (hscalar : ContDiffOn ℝ 1 scalar (ball base radius))
    (hpositive : ∀ point ∈ ball base radius ∩ closedUpperHalfSpace normal, (matrix point).PosDef) :
    ContinuousOn (upperProfileSource normal scale hscale matrix tensor density prescribed capillarity scalar)
      (ball base radius ∩ closedUpperHalfSpace normal) := by
  let upper := ball base radius ∩ closedUpperHalfSpace normal
  have hvalue : ContinuousOn prescribed upper := fun point hp =>
    ((hprescribed point hp).continuousWithinAt).mono inter_subset_right
  have hprescribedGradient : ContinuousOn (gradientWithin prescribed (closedUpperHalfSpace normal)) upper := by
    intro point hp
    have hderivative := (hprescribed point hp).fderivWithin_right
      (uniqueDiffOn_closedUpperHalfSpace normal) (m := 0) (by norm_num) hp.2
    exact (((InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.continuousAt).comp_continuousWithinAt
      hderivative.continuousWithinAt).mono inter_subset_right
  have hscalarGradient : ContinuousOn (gradient scalar) upper :=
    ((InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (hscalar.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)).mono inter_subset_left
  have hframe : ContinuousOn (fun point => positiveMatrixFrame (matrix point)) upper := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact positiveMatrixFrame_continuous (fun point : upper => matrix point)
      hmatrix.domRestrict (fun point => (hpositive point point.property).posSemidef)
  have htensorField : ContinuousOn (fun point => CoordinateInitialData.matrixForm (tensor point)) upper :=
    CoordinateInitialData.matrixForm_contDiff.continuous.comp_continuousOn htensor
  have hsource := metricProfileSource_continuous scale hscale
    (fun point : upper => positiveMatrixFrame (matrix point)) hframe.domRestrict
    (fun point : upper => density point) (fun point : upper => prescribed point)
    hdensity.domRestrict hvalue.domRestrict
    (fun point : upper => CoordinateInitialData.matrixForm (tensor point)) htensorField.domRestrict
    (fun point : upper => gradientWithin prescribed (closedUpperHalfSpace normal) point)
    hprescribedGradient.domRestrict
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (hsource.comp (continuous_id.prodMk hscalarGradient.domRestrict)).sub
    ((continuous_const.mul hdensity.domRestrict).mul
      (hscalar.continuousOn.mono inter_subset_left).domRestrict)

namespace ZeroDirichletProfileC1Witness

variable {normal : SpatialIndex} {base : SpatialPoint} {outerRadius radius : ℝ}
  {scale : ℝ} {hscale : 0 < scale} {matrix : TensorField}
  {density prescribed : SpatialPoint → ℝ}
  {graph : H1amb (openUpperHalfBall normal base outerRadius)} {sourceBound slopeBound : ℝ}

theorem exists_C2_upper_of_C1_holder_prescribed
    (witness : ZeroDirichletProfileC1Witness normal base outerRadius radius scale hscale
      matrix density prescribed graph sourceBound slopeBound)
    (hbase : base normal = 0) (hradius : 0 < radius)
    (tensor : TensorField) (capillarity : ℝ)
    (hpositive : ∀ point, 0 ≤ point normal → (matrix point).PosDef)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point ∈ ball base (radius / 8), point normal = 0 → matrix point row column = 0)
    (hmatrix : ∀ point ∈ ball base (radius / 8) ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ ∞ matrix (closedUpperHalfSpace normal) point)
    (htensor : ∀ point ∈ ball base (radius / 8) ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ ∞ tensor (closedUpperHalfSpace normal) point)
    (hdensity : ∀ point ∈ ball base (radius / 8) ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ ∞ density (closedUpperHalfSpace normal) point)
    (hprescribed : ∀ point ∈ ball base (radius / 8) ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 prescribed (closedUpperHalfSpace normal) point)
    (prescribedConstant prescribedExponent : ℝ≥0) (hprescribedExponent : 0 < prescribedExponent)
    (hprescribedHolder : HolderOnWith prescribedConstant prescribedExponent
      (gradientWithin prescribed (closedUpperHalfSpace normal))
      (closedBall base (radius / 8) ∩ closedUpperHalfSpace normal))
    (hsource : (witness.upper_forcing : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall normal base (radius / 8))]
        upperProfileSource normal scale hscale matrix tensor density prescribed capillarity witness.representative) :
    ∃ innerRadius > (0 : ℝ), innerRadius < radius / 8 ∧
      ContDiffOn ℝ 2 witness.representative (closedBall base innerRadius ∩ closedUpperHalfSpace normal) := by
  let half := closedUpperHalfSpace normal
  let flux := upperProfileJointFlux scale hscale matrix density prescribed 0
  let source := upperProfileSource normal scale hscale matrix tensor density prescribed capillarity witness.representative
  have hpositiveNear (point : SpatialPoint) (hp : point ∈ half) :
      ∀ᶠ other in 𝓝[half] point, (matrix other).PosDef := by
    filter_upwards [self_mem_nhdsWithin] with other ho
    exact hpositive other ho
  have hflux (point : SpatialPoint) (hp : point ∈ ball base (radius / 8) ∩ half) (slope : SpatialPoint) :
      ContDiffWithinAt ℝ 1 flux (half ×ˢ univ) (point, slope) :=
    metricViscousProfileFlux_contDiffWithinAt_one normal scale hscale matrix density prescribed 0 hp.2
      (hmatrix point hp) (hdensity point hp) (hprescribed point hp) (hpositiveNear point hp.2) slope
  have hsourceContinuous : ContinuousOn source (ball base (radius / 8) ∩ half) :=
    upperProfileSource_continuousOn_of_C1 normal base (radius / 8) scale hscale matrix tensor
      density prescribed witness.representative capillarity
      (fun point hp => ((hmatrix point hp).continuousWithinAt).mono inter_subset_right)
      (fun point hp => ((htensor point hp).continuousWithinAt).mono inter_subset_right)
      (fun point hp => ((hdensity point hp).continuousWithinAt).mono inter_subset_right)
      hprescribed witness.representative_C1 (fun point hp => hpositive point hp.2)
  obtain ⟨gradientRadius, hgradientRadius, hgradientSmall, scalarExponent, hscalarExponent,
      _hscalarOne, scalarConstant, hscalarHolder⟩ :=
    exists_gradient_holder_of_partial_bounds base (by positivity : 0 < radius / 8)
      witness.representative witness.representative_holder
  let commonRadius := min (gradientRadius / 2) (1 / 2)
  have hcommonRadius : 0 < commonRadius := lt_min (half_pos hgradientRadius) (by norm_num)
  have hcommonGradient : commonRadius < gradientRadius :=
    (min_le_left _ _).trans_lt (half_lt_self hgradientRadius)
  have hcommonSmall : commonRadius < radius / 8 := hcommonGradient.trans_le hgradientSmall
  have hsmall (point : SpatialPoint) (hp : point ∈ ball base commonRadius ∩ half) :
      point ∈ ball base (radius / 8) ∩ half := ⟨ball_subset_ball hcommonSmall.le hp.1, hp.2⟩
  have hclosedSmall (point : SpatialPoint) (hp : point ∈ closedBall base commonRadius ∩ half) :
      point ∈ closedBall base (radius / 8) ∩ half :=
    ⟨closedBall_subset_closedBall hcommonSmall.le hp.1, hp.2⟩
  have hdiameter {first second : SpatialPoint}
      (hf : first ∈ closedBall base commonRadius) (hs : second ∈ closedBall base commonRadius) :
      edist first second ≤ (1 : ℝ≥0∞) := by
    have htriangle := dist_triangle first base second
    have hfirst := mem_closedBall.mp hf
    have hsecond := mem_closedBall.mp hs
    rw [dist_comm base second] at htriangle
    have hhalf : commonRadius ≤ 1 / 2 := min_le_right _ _
    have hbound : dist first second ≤ 1 := by linarith
    simpa only [edist_dist, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hbound
  have hdiamPair (x : SpatialPoint) (hx : x ∈ closedBall base commonRadius ∩ half)
      (y : SpatialPoint) (hy : y ∈ closedBall base commonRadius ∩ half) : edist x y ≤ (1 : ℝ≥0∞) :=
    hdiameter hx.1 hy.1
  have hdiamBall (x : SpatialPoint) (hx : x ∈ ball base commonRadius)
      (y : SpatialPoint) (hy : y ∈ ball base commonRadius) : edist x y ≤ (1 : ℝ≥0∞) :=
    hdiameter (ball_subset_closedBall hx) (ball_subset_closedBall hy)
  let exponent := min prescribedExponent (min scalarExponent 1)
  have hexponent : 0 < exponent := lt_min hprescribedExponent (lt_min hscalarExponent zero_lt_one)
  have hexponentOne : exponent ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hprescribedCommon : HolderOnWith prescribedConstant exponent
      (gradientWithin prescribed half) (closedBall base commonRadius ∩ half) := by
    simpa only [NNReal.one_rpow, mul_one] using
      HolderOnWith.of_le hdiamPair
        (hprescribedHolder.mono (fun point hp => hclosedSmall point hp)) (min_le_left prescribedExponent (min scalarExponent 1))
  have hscalarCommon : HolderOnWith scalarConstant exponent (gradient witness.representative)
      (ball base commonRadius) := by
    simpa only [NNReal.one_rpow, mul_one] using
      HolderOnWith.of_le hdiamBall
        (hscalarHolder.mono (ball_subset_ball hcommonGradient.le))
        ((min_le_right prescribedExponent (min scalarExponent 1)).trans (min_le_left _ _))
  obtain ⟨holderRadius, hholderRadius, hholderSmall, constant, hupperHolder, hforcingHolder⟩ :=
    exists_upper_profile_first_jet_holder normal base hbase.ge commonRadius hcommonRadius
      scale hscale matrix tensor density prescribed witness.representative 0 capillarity
      (fun point hp => hmatrix point (hsmall point hp))
      (htensor base ⟨mem_ball_self (by positivity), hbase.ge⟩)
      (fun point hp => hdensity point (hsmall point hp))
      (fun point hp => hprescribed point (hsmall point hp))
      (witness.representative_C1.mono (ball_subset_ball hcommonSmall.le))
      (fun point hp => hpositive point hp.2) prescribedConstant scalarConstant exponent
      hexponent hexponentOne hprescribedCommon hscalarCommon
  have hholderOuter : holderRadius < radius / 8 := hholderSmall.trans hcommonSmall
  let entries : TensorField := fun point row column =>
    upperJointFluxPrincipal normal flux witness.representative point (spatialDirection column) row
  have hmatrixMap (point : SpatialPoint) :
      Elliptic.matrixCLM (entries point) = upperJointFluxPrincipal normal flux witness.representative point := by
    ext vector row
    have hvector : vector = ∑ column : SpatialIndex, vector column • spatialDirection column := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, spatialDirection]
        using ((EuclideanSpace.basisFun SpatialIndex ℝ).sum_repr vector).symm
    rw [Elliptic.matrixCLM_apply]
    conv_rhs => rw [hvector]
    change _ = ((EuclideanSpace.proj (𝕜 := ℝ) row).comp
      (upperJointFluxPrincipal normal flux witness.representative point))
      (∑ column : SpatialIndex, vector column • spatialDirection column)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro column _
    rw [map_smul, smul_eq_mul]
    exact mul_comm _ _
  have hentryHolder (row column : SpatialIndex) : HolderOnWith constant exponent
      (fun point => entries point row column) (closedBall base holderRadius ∩ half) := by
    rw [← Real.toNNReal_coe (r := constant)]
    apply CompactFlatHessian.holderOnWith_of_real_distance_bound (constant : ℝ) constant.coe_nonneg exponent
    intro first hf second hs
    have hbound := hupperHolder.dist_le hf hs
    rw [dist_eq_norm] at hbound
    let difference := upperJointFluxPrincipal normal flux witness.representative first -
      upperJointFluxPrincipal normal flux witness.representative second
    have hcoordinate : ‖(difference (spatialDirection column)) row‖ ≤ ‖difference‖ :=
      (PiLp.norm_apply_le _ row).trans
        (difference.unit_le_opNorm (spatialDirection column) (by simp [spatialDirection, PiLp.norm_single]))
    simpa only [entries, difference, Real.dist_eq, Real.norm_eq_abs,
      ContinuousLinearMap.sub_apply, PiLp.sub_apply] using hcoordinate.trans hbound
  have htrace (row column : SpatialIndex) (hcross : ¬(row = normal ↔ column = normal))
      (point : SpatialPoint) (hp : point ∈ closedBall base holderRadius) (hface : point normal = 0) :
      entries point row column = 0 := by
    have hsmallAt : point ∈ ball base (radius / 8) := closedBall_subset_ball hholderOuter hp
    have hprincipal := upperJointFluxPrincipal_apply_eq_slope_derivative normal flux witness.representative
      hface.ge (hflux point ⟨hsmallAt, hface.ge⟩ _)
    change (upperJointFluxPrincipal normal flux witness.representative point (spatialDirection column)) row = 0
    rw [hprincipal]
    unfold flux upperProfileJointFlux
    rw [(hasFDerivAt_metricViscousProfileFlux scale hscale
      (fun other => positiveMatrixFrame (matrix other)) density prescribed 0 point _).fderiv]
    have hparity := witness.gradient_reflection hbase hsmallAt
    rw [reflection_fix_of_normal_zero normal point hface] at hparity
    change (metricProfileSlopeDerivative scale hscale (fun _ => positiveMatrixFrame (matrix point))
      (fun _ => density point) (fun _ => prescribed point) 0 0
      (gradient witness.representative point) (spatialDirection column)) row = 0
    exact metricProfileSlopeDerivative_mixed_zero normal scale hscale _ (hpositive point hface.ge)
      _ _ 0 _ (fun first second hc => hmixed first second hc point hsmallAt hface) hparity row column hcross
  have hfullHolder := reflectedMatrix_operator_holderOn_closedBall normal base hbase
    holderRadius entries hentryHolder htrace
  have hfield : (fun point => Elliptic.matrixCLM (reflectedMatrix normal entries point)) =
      reflectedCoefficient normal (upperJointFluxPrincipal normal flux witness.representative) := by
    funext point
    rw [← reflectedCoefficient_eq_matrix]
    congr 1
    funext other
    exact hmatrixMap other
  rw [hfield] at hfullHolder
  obtain ⟨innerRadius, hinnerRadius, hinnerHolder, hC2⟩ :=
    witness.exists_C2_upper_of_C1_holder_fields hbase holderRadius hholderRadius hholderOuter
      hpositive hflux source hsourceContinuous hsource (6 * constant) constant exponent
      hexponent hfullHolder hforcingHolder
  exact ⟨innerRadius, hinnerRadius, hinnerHolder.trans hholderOuter, hC2⟩

end ZeroDirichletProfileC1Witness

end

end JSPPenrose.CoupledWarp
