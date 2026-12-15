module

public import JSPPenrose.CoupledClassicalEquation
public import JSPPenrose.IntrinsicH1CoordinatePartials
public import JSPPenrose.IntrinsicLocalSourceIdentity

/-! The original coordinate weak equation holds pointwise for a C² representative. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev

private theorem integrable_product_on_test_support
    (region : Set SpatialPoint) (coefficient test : SpatialPoint → ℝ)
    (hcoefficient : ContinuousOn coefficient region) (htest : Continuous test)
    (hcompact : HasCompactSupport test) (hsupport : tsupport test ⊆ region) :
    Integrable (fun point => coefficient point * test point) volume := by
  have hlocal : IntegrableOn (fun point => coefficient point * test point) (tsupport test) volume :=
    ((hcoefficient.mono hsupport).mul htest.continuousOn).integrableOn_compact hcompact
  apply hlocal.integrable_of_forall_notMem_eq_zero
  intro point hpoint
  rw [image_eq_zero_of_notMem_tsupport hpoint, mul_zero]

theorem trace_of_coordinate_weak_C2
    (region : Opens SpatialPoint) (base tensor : TensorField) (prescribed : SpatialPoint → ℝ)
    (hbase : ContDiffOn ℝ ∞ base region) (htensor : ContDiffOn ℝ ∞ tensor region)
    (hprescribed : ContDiffOn ℝ ∞ prescribed region)
    (hpositive : ∀ point ∈ region, (base point).PosDef)
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first))
    (scale : ℝ) (hscale : 0 < scale) (viscosity capillarity : ℝ)
    (graph : H1amb region) (hgraph : graph ∈ W12 region)
    (scalar : SpatialPoint → ℝ) (hC2 : ContDiffOn ℝ 2 scalar region)
    (hvalue : scalar =ᵐ[volume.restrict region] graph 0)
    (hequation : ∀ test : SpatialPoint → ℝ, IsTestFn region test →
      (∫ point in region, inner ℝ
        (metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame ((base other)⁻¹))
          (fun other => Real.sqrt (base other).det) prescribed viscosity point
          (ManifoldMixedGraph.coordinateGradientMap region graph point)) (gradient test point)) +
        capillarity * (∫ point in region, Real.sqrt (base point).det * graph 0 point * test point) =
      ∫ point in region, metricProfileSource scale hscale
        (fun other => positiveMatrixFrame ((base other)⁻¹)) (fun other => Real.sqrt (base other).det)
        prescribed (fun other => CoordinateInitialData.matrixForm (tensor other)) (gradient prescribed) point
        (ManifoldMixedGraph.coordinateGradientMap region graph point) * test point) :
    let height := fun point => profileHeight scale hscale
      (prescribed point, positiveMatrixFrame ((base point)⁻¹) (gradient scalar point))
    (∀ point ∈ region, heightResidual (profileLapse scale)
        (WarpedGraph.gradientPairing base scalar scalar point) (height point) = prescribed point) ∧
      ∀ point ∈ region,
        (∑ first, ∑ second, coordinateCoupledPrincipal base (profileLapse scale) height scalar point first second *
          (tensor point first second + coordinateFluxWeight base (profileLapse scale) height scalar point *
            coordinateHessian base scalar point first second)) +
        viscosity * (∑ first, ∑ second, (base point)⁻¹ first second * coordinateHessian base scalar point first second) =
          capillarity * scalar point := by
  let matrix := fun point => (base point)⁻¹
  let density := fun point => Real.sqrt (base point).det
  let flux := fun pair : SpatialPoint × SpatialPoint =>
    metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame (matrix other))
      density prescribed viscosity pair.1 pair.2
  let source := fun pair : SpatialPoint × SpatialPoint =>
    metricProfileSource scale hscale (fun other => positiveMatrixFrame (matrix other)) density prescribed
      (fun other => CoordinateInitialData.matrixForm (tensor other)) (gradient prescribed) pair.1 pair.2
  let height := fun point => profileHeight scale hscale
    (prescribed point, positiveMatrixFrame (matrix point) (gradient scalar point))
  have hmatrix : ContDiffOn ℝ ∞ matrix region := fun point hpoint =>
    (contDiffAt_tensor_inverse ((hbase point hpoint).contDiffAt (region.isOpen.mem_nhds hpoint))
      (hpositive point hpoint).det_pos.ne').contDiffWithinAt
  have hdensity : ContDiffOn ℝ ∞ density region := by
    intro point hpoint
    have hentry (first second : SpatialIndex) : ContDiffAt ℝ ∞ (fun other => base other first second) point :=
      (tensorEntryMap first second).contDiff.contDiffAt.comp point
        ((hbase point hpoint).contDiffAt (region.isOpen.mem_nhds hpoint))
    exact ((contDiffAt_tensor_det hentry).sqrt (hpositive point hpoint).det_pos.ne').contDiffWithinAt
  have hmatrixPositive : ∀ point ∈ (region : Set SpatialPoint), (matrix point).PosDef :=
    fun point hpoint => (hpositive point hpoint).inv
  have hgradient : ContDiffOn ℝ 1 (gradient scalar) region := by
    intro point hpoint
    change ContDiffWithinAt ℝ 1
      (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ scalar other)) region point
    exact ((InnerProductSpace.toDual ℝ SpatialPoint).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      point (((hC2 point hpoint).contDiffAt (region.isOpen.mem_nhds hpoint)).fderiv_right
        (m := 1) (by norm_num))).contDiffWithinAt
  have hfluxJoint := metricViscousProfileFlux_contDiffOn scale hscale matrix density prescribed
    region region.isOpen hmatrix hdensity hprescribed hmatrixPositive viscosity
  have hsourceJoint := metricProfileSource_gradient_contDiffOn scale hscale matrix tensor density prescribed
    region region.isOpen hmatrix htensor hdensity hprescribed hmatrixPositive
  have hfluxContinuous : ContinuousOn (fun point => flux (point, gradient scalar point)) region :=
    hfluxJoint.continuousOn.comp (continuousOn_id.prodMk hgradient.continuousOn)
      (fun point hpoint => ⟨hpoint, mem_univ _⟩)
  have hsourceContinuous : ContinuousOn (fun point => source (point, gradient scalar point)) region :=
    hsourceJoint.continuousOn.comp (continuousOn_id.prodMk hgradient.continuousOn)
      (fun point hpoint => ⟨hpoint, mem_univ _⟩)
  have hpartials := ManifoldMixedGraph.coordinate_partials_eq_of_mem_W12 region.isOpen graph hgraph scalar
    (hC2.of_le (by norm_num)) hvalue.symm
  have hgradientAE : ManifoldMixedGraph.coordinateGradientMap region graph =ᵐ[volume.restrict region]
      gradient scalar := by
    filter_upwards [ManifoldMixedGraph.coordinateGradientMap_ae region graph, ae_all_iff.mpr hpartials]
      with point hvector hpartial
    rw [hvector]
    ext direction
    exact (hpartial direction).trans (gradient_coordinate_apply _ _ direction).symm
  have hweak : ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
      tsupport test ⊆ region →
      (∑ index : SpatialIndex, ∫ point, flux (point, gradient scalar point) index * partialD index test point) =
        ∫ point, (source (point, gradient scalar point) - capillarity * density point * scalar point) * test point := by
    intro test htest hcompact hsupport
    have h := hequation test ⟨htest, hcompact, hsupport⟩
    have hfluxEqual : (∫ point in region, inner ℝ
        (flux (point, ManifoldMixedGraph.coordinateGradientMap region graph point)) (gradient test point)) =
        ∫ point in region, inner ℝ (flux (point, gradient scalar point)) (gradient test point) := by
      apply integral_congr_ae
      filter_upwards [hgradientAE] with point hpoint
      rw [hpoint]
    have hvalueEqual : (∫ point in region, density point * graph 0 point * test point) =
        ∫ point in region, density point * scalar point * test point := by
      apply integral_congr_ae
      filter_upwards [hvalue] with point hpoint
      rw [← hpoint]
    have hsourceEqual : (∫ point in region,
        source (point, ManifoldMixedGraph.coordinateGradientMap region graph point) * test point) =
        ∫ point in region, source (point, gradient scalar point) * test point := by
      apply integral_congr_ae
      filter_upwards [hgradientAE] with point hpoint
      rw [hpoint]
    rw [hfluxEqual, hvalueEqual, hsourceEqual] at h
    have htestZero (point : SpatialPoint) (hpoint : point ∉ region) : test point = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hp => hpoint (hsupport hp))
    have hgradientZero (point : SpatialPoint) (hpoint : point ∉ region) : gradient test point = 0 := by
      unfold gradient
      rw [fderiv_of_notMem_tsupport ℝ (fun hp => hpoint (hsupport hp)), map_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun point hpoint => by rw [hgradientZero point hpoint, inner_zero_right]),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun point hpoint => by rw [htestZero point hpoint, mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun point hpoint => by rw [htestZero point hpoint, mul_zero])] at h
    have hterms (index : SpatialIndex) : Integrable
        (fun point => flux (point, gradient scalar point) index * partialD index test point) volume := by
      exact integrable_product_on_test_support region _ _
        ((EuclideanSpace.proj (𝕜 := ℝ) index).continuous.comp_continuousOn hfluxContinuous)
        ((htest.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hcompact.fderiv_apply ℝ (spatialDirection index))
        ((tsupport_fderiv_apply_subset ℝ (spatialDirection index)).trans hsupport)
    have hsum : (∑ index : SpatialIndex, ∫ point,
        flux (point, gradient scalar point) index * partialD index test point) =
        ∫ point, inner ℝ (flux (point, gradient scalar point)) (gradient test point) := by
      rw [← integral_finsetSum _ (fun index _ => hterms index)]
      apply integral_congr_ae
      exact Eventually.of_forall fun point => by
        simp only [PiLp.inner_apply, Real.inner_apply, gradient_coordinate_apply, ← partialD_eq_partialDerivative]
    have hsourceProduct := integrable_product_on_test_support region _ _ hsourceContinuous
      htest.continuous hcompact hsupport
    have hvalueProduct : Integrable (fun p => density p * scalar p * test p) volume := by
      simpa only [Pi.mul_apply] using integrable_product_on_test_support region _ _
        (hdensity.continuousOn.mul hC2.continuousOn) htest.continuous hcompact hsupport
    rw [hsum]
    calc
      _ = (∫ point, source (point, gradient scalar point) * test point) -
          capillarity * (∫ point, density point * scalar point * test point) := by linarith only [h]
      _ = _ := by
        rw [← integral_const_mul, ← integral_sub hsourceProduct (hvalueProduct.const_mul capillarity)]
        apply integral_congr_ae
        exact Eventually.of_forall fun point => by ring
  have hheight (point : SpatialPoint) (hpoint : point ∈ region) :
      heightResidual (profileLapse scale) (WarpedGraph.gradientPairing base scalar scalar point)
        (height point) = prescribed point := by
    have h := profileHeight_equation scale hscale
      (prescribed point, positiveMatrixFrame (matrix point) (gradient scalar point))
    rwa [frame_coordinate_norm_sq base scalar (hpositive point hpoint)] at h
  have htrace := classical_coupled_trace_of_weak_equation region base tensor height prescribed scalar
    hbase htensor hprescribed hpositive hsymmetric hC2 scale hscale viscosity capillarity hheight hweak
  exact ⟨hheight, htrace⟩

end
end JSPPenrose.CoupledWarp
