import JSPPenrose.BrayHalfPotentialExtension

/-! The spatial linear interior regularity argument with a smooth zeroth order coefficient. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Spectrum
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open InteriorSobolevAlgebra
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

theorem congr_potential
    {region : Set SpatialPoint} (hregion : MeasurableSet region)
    (first second : TensorField) (pot pot' source function : SpatialPoint → ℝ)
    (derivative : SpatialIndex → SpatialPoint → ℝ)
    (hprincipal : EqOn first second region) (hq : EqOn pot pot' region)
    (hsolution : LocalWeakSol region first (fun _ _ => 0) pot
      source function derivative) :
    LocalWeakSol region second (fun _ _ => 0) pot'
      source function derivative := by
  intro test htest hsupport hsubset
  have hweak := hsolution test htest hsupport hsubset
  have hprincipalIntegral (row column : SpatialIndex) :
      (∫ point in region, second point row column * derivative row point * partialD column test point) =
        ∫ point in region, first point row column * derivative row point * partialD column test point := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    rw [hprincipal hpoint]
  have hsourceIntegral : (∫ point in region, pot' point * function point * test point) =
      ∫ point in region, pot point * function point * test point := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    rw [hq hpoint]
  simpa only [zero_mul, integral_zero, Finset.sum_const_zero, add_zero,
    hprincipalIntegral, hsourceIntegral] using hweak

theorem smooth_solution (principal : TensorField) (potential source : SpatialPoint → ℝ)
    (base : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (hprincipal : ∀ point ∈ ball base radius, ContDiffAt ℝ ∞ principal point)
    (hsymmetric : ∀ point ∈ ball base radius,
      (Elliptic.matrixCLM (principal point) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hpositive : ∀ point ∈ ball base radius, ∀ vector : SpatialPoint, vector ≠ 0 →
      0 < ⟪Elliptic.matrixCLM (principal point) vector, vector⟫)
    (hpotential : ∀ point ∈ ball base radius, ContDiffAt ℝ ∞ potential point)
    (hsource : ∀ point ∈ ball base radius, ContDiffAt ℝ ∞ source point)
    (graph : H1amb (ball base radius)) (hgraph : graph ∈ W12 (ball base radius))
    (hweak : LocalWeakSol (ball base radius) principal (fun _ _ => 0) potential
      source (graph 0) (fun index => graph index.succ)) :
    ∃ representative : SpatialPoint → ℝ,
      ContDiffOn ℝ ∞ representative (ball base (radius / 8)) ∧
      (representative =ᵐ[volume.restrict (ball base (radius / 8))] (graph 0 : SpatialPoint → ℝ)) := by
  have hhalf : 0 < radius / 2 := half_pos hradius
  have hhalfRadius : radius / 2 < radius := half_lt_self hradius
  have hquarter : 0 < radius / 4 := by linarith
  have heighth : 0 < radius / 8 := by linarith
  obtain ⟨extension, neighborhood, ellipticity, bounds, hextension, _hsupport, _hopen, hneighborhood,
      _hcompact, _hclosure, hequal, _hellipticity, helliptic, hbounds, hbound⟩ :=
    Elliptic.exists_smooth_uniformlyElliptic_matrix_extension principal (closedBall base (radius / 2))
      (ball base radius) (isCompact_closedBall base (radius / 2)) ⟨base, mem_closedBall_self hhalf.le⟩
      isOpen_ball (closedBall_subset_ball hhalfRadius) hprincipal hsymmetric hpositive
  obtain ⟨q,bd,hq,_,heq,hbd,hbd'⟩ := potential_extension potential (closedBall base (radius/2))
    (ball base radius) (isCompact_closedBall _ _) isOpen_ball (closedBall_subset_ball hhalfRadius) hpotential
  let principalOp := Elliptic.fullOpOfMatrixExtension extension hextension ellipticity helliptic bounds hbounds hbound
  let operator := operatorWithPotential principalOp q hq bd hbd hbd'
  have hcoefficients (order : ℕ) : IsCkCoeff operator.toEllipticCoeff order :=
    WeakRegularizedSource.isCkCoeff_of_smooth_matrix operator.toEllipticCoeff extension rfl hextension bounds hbounds hbound order
  have hA1 : IsC1Coeff operator.toEllipticCoeff := (hcoefficients 1).toIsC1Coeff (by norm_num)
  let region := ball base (radius / 2)
  let value := restrictL2 (Ω := region) (extendL2 isOpen_ball.measurableSet (graph 0))
  let gradient (index : SpatialIndex) := restrictL2 (Ω := region)
    (extendL2 isOpen_ball.measurableSet (graph index.succ))
  let localGraph : H1amb region := WithLp.toLp 2 (Fin.cons value gradient)
  have hsubset : region ⊆ ball base radius := ball_subset_ball hhalfRadius.le
  have hvalue : (value : SpatialPoint → ℝ) =ᵐ[volume.restrict region] (graph 0 : SpatialPoint → ℝ) :=
    coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet hsubset (graph 0)
  have hgradient (index : SpatialIndex) : (gradient index : SpatialPoint → ℝ)
      =ᵐ[volume.restrict region] (graph index.succ : SpatialPoint → ℝ) :=
    coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet hsubset (graph index.succ)
  have hlocalWeak : HasWeakGradOn region value (fun index => gradient index) :=
    ((EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hgraph).mono hsubset).congr_ae hvalue.symm
      (fun index => (hgradient index).symm)
  have hsourceMem : MemLp source 2 (volume.restrict region) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact isOpen_ball.measurableSet
      (isCompact_closedBall base (radius / 2)) ball_subset_closedBall
      (fun point hp => (hsource point (closedBall_subset_ball hhalfRadius hp)).continuousAt.continuousWithinAt) 2
  let sourceClass := hsourceMem.toLp source
  have hrestricted : LocalWeakSol region operator.a operator.b operator.c source value (fun index => gradient index) := by
    have hactual : LocalWeakSol region principal (fun _ _ => 0) potential
        source (graph 0) (fun index => graph index.succ) := by
      intro test htest hsupport htestRegion
      have hplain (factor : SpatialPoint → ℝ) :
          (∫ point in region, factor point * test point) = ∫ point in ball base radius, factor point * test point :=
        WeakComparison.setIntegral_eq_on_larger_domain hsubset _ (fun point hp => by
          rw [image_eq_zero_of_notMem_tsupport (fun hs => hp (htestRegion hs)), mul_zero])
      have hpartial (factor : SpatialPoint → ℝ) (direction : SpatialIndex) :
          (∫ point in region, factor point * partialD direction test point) =
            ∫ point in ball base radius, factor point * partialD direction test point :=
        WeakComparison.setIntegral_eq_on_larger_domain hsubset _ (fun point hp => by
          rw [show partialD direction test point = 0 from image_eq_zero_of_notMem_tsupport
            (fun hs => hp (htestRegion (tsupport_partialD_subset direction test hs))), mul_zero])
      simp_rw [hplain, hpartial]
      exact hweak test htest hsupport (htestRegion.trans hsubset)
    have hextended : LocalWeakSol region operator.a operator.b operator.c source
        (graph 0) (fun index => graph index.succ) :=
      congr_potential isOpen_ball.measurableSet principal extension potential q source
        (graph 0) (fun index => graph index.succ)
        (fun point hp => (hequal (hneighborhood (ball_subset_closedBall hp))).symm)
        (fun _ hp => (heq (ball_subset_closedBall hp)).symm) hactual
    exact localWeakSol_congr_representatives operator hvalue.symm EventuallyEq.rfl
      (fun index => (hgradient index).symm) hextended
  have hsolution : IsLocalWeakSolution operator region localGraph sourceClass := by
    have h := isLocalWeakSolution_of_localWeakSol operator (Lp.memLp value)
      (fun index => Lp.memLp (gradient index)) hsourceMem hlocalWeak hrestricted
    have hclass (entry : L2D region) : (Lp.memLp entry).toLp entry = entry := Lp.ext (Lp.memLp entry).coeFn_toLp
    simpa only [hclass] using h
  have hfamily (order : ℕ) : Nonempty (HasIteratedWeakDerivOn (ball base (3 * radius / 8)) (order + 2)
      (restrictL2 (Ω := ball base (3 * radius / 8)) (extendL2 isOpen_ball.measurableSet value))) := by
    obtain ⟨hmem, sourceDerivatives, _hjets⟩ := exists_iteratedWeakDerivatives_of_contDiffAt_ball order base
      (radius / 2) source (fun point hp => (hsource point (closedBall_subset_ball hhalfRadius hp)).of_le (by simp))
    have hsourceClass : hmem.toLp source = sourceClass := Lp.ext (hmem.coeFn_toLp.trans hsourceMem.coeFn_toLp.symm)
    let derivatives := sourceDerivatives.congr hsourceClass
    obtain ⟨bound, _hbound, hsourceBound⟩ := HalfBallHigherEmbedding.exists_iteratedL2Bound derivatives
    obtain ⟨_constant, _hconstant, hregularity⟩ := higher_interior_regularity_W12 operator isOpen_ball.measurableSet
      isOpen_ball hA1 order (hcoefficients (order + 1)).toIsWkInftyCoeff
      (smooth_potential principalOp q hq bd hbd hbd' order)
        (isCompact_closedBall base (3 * radius / 8)) (closedBall_subset_ball (by linarith : 3 * radius / 8 < radius / 2))
    obtain ⟨higher, _hhigher⟩ := hregularity localGraph sourceClass bound derivatives hsourceBound hsolution
    have hrestrictedFamily := higher.restrict isClosed_closedBall.measurableSet isOpen_ball.measurableSet ball_subset_closedBall
    rw [BoundaryH3.restrictL2_extendL2_trans isOpen_ball.measurableSet isClosed_closedBall.measurableSet
      isOpen_ball.measurableSet ball_subset_closedBall
      (closedBall_subset_ball (by linarith : 3 * radius / 8 < radius / 2))] at hrestrictedFamily
    exact ⟨hrestrictedFamily⟩
  obtain ⟨baseFamily⟩ := hfamily 0
  have hweakBase : HasWeakGradOn (ball base (3 * radius / 8)) (baseFamily.D [])
      (fun index => baseFamily.D [index]) := by
    rw [baseFamily.D_nil]
    intro test htest hsupport htestBall index
    exact baseFamily.hasWeakDerivOn_D_singleton index test htest hsupport htestBall
  have hweakFirst (index : SpatialIndex) : HasWeakGradOn (ball base (3 * radius / 8)) (baseFamily.D [index])
      (fun direction => baseFamily.D [direction, index]) := by
    intro test htest hsupport htestBall direction
    exact baseFamily.D_step direction [index] (by simp) test htest hsupport htestBall
  obtain ⟨representative, hrepresentative, _constant, hholder⟩ :=
    exists_holder_representative_of_L2_second_weak_derivatives base hquarter (by linarith)
      (baseFamily.D []) (fun index => baseFamily.D [index]) (fun index direction => baseFamily.D [direction, index])
      hweakBase hweakFirst (Lp.memLp (baseFamily.D []))
      (fun index => Lp.memLp (baseFamily.D [index])) (fun index direction => Lp.memLp (baseFamily.D [direction, index]))
  have hrepresentativeValue : representative =ᵐ[volume.restrict (ball base (radius / 4))] (value : SpatialPoint → ℝ) := by
    have h := coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet
      isOpen_ball.measurableSet (ball_subset_ball (by linarith : 3 * radius / 8 ≤ radius / 2)) value
    rw [baseFamily.D_nil] at hrepresentative
    exact hrepresentative.trans (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) h)
  have hsmooth : ContDiffOn ℝ ∞ representative (ball base (radius / 8)) := by
    intro point hp
    apply contDiffWithinAt_infty.mpr
    intro order
    obtain ⟨family⟩ := hfamily order
    have hfamilyInner := family.restrict isOpen_ball.measurableSet isOpen_ball.measurableSet
      (ball_subset_ball (by linarith : radius / 4 ≤ 3 * radius / 8))
    rw [BoundaryH3.restrictL2_extendL2_trans isOpen_ball.measurableSet isOpen_ball.measurableSet
      isOpen_ball.measurableSet (ball_subset_ball (by linarith : radius / 4 ≤ 3 * radius / 8))
      (ball_subset_ball (by linarith : 3 * radius / 8 ≤ radius / 2))] at hfamilyInner
    apply contDiffOn_of_ball_hasIteratedWeakDerivOn order base heighth (by linarith)
      _ hfamilyInner representative (hholder.continuousOn (by norm_num)) ?_ point hp
    exact (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
      (ball_subset_ball (by linarith : radius / 4 ≤ radius / 2)) value).trans hrepresentativeValue.symm
  refine ⟨representative, hsmooth, ?_⟩
  exact Filter.EventuallyEq.trans
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith : radius / 8 ≤ radius / 4))
      hrepresentativeValue)
    (ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (by linarith : radius / 8 ≤ radius / 2)) hvalue)

end JSPPenrose.BrayHalf.Spectrum
