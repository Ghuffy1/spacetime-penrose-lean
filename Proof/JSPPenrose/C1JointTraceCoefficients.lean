module
public import JSPPenrose.C1ProfileJointFlux
public import JSPPenrose.CoupledClassicalEquation
public import JSPPenrose.ChartSecondFundamentalFormRegularity

/-! Regularity of the joint flux and of the composed source uses one input derivative. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace JSPPenrose.CoupledWarp
noncomputable section
open Filter Set
open scoped ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise

theorem metricViscousProfileFlux_contDiffOn_one (scale : ℝ) (hscale : 0 < scale)
    (matrix : SpatialPoint → CovariantTensor) (density prescribed : SpatialPoint → ℝ)
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (hmatrix : ContDiffOn ℝ ∞ matrix region) (hdensity : ContDiffOn ℝ ∞ density region)
    (hprescribed : ContDiffOn ℝ 1 prescribed region)
    (hpositive : ∀ point ∈ region, (matrix point).PosDef) (viscosity : ℝ) :
    ContDiffOn ℝ 1 (fun pair : SpatialPoint × SpatialPoint =>
      metricViscousProfileFlux scale hscale (fun point => positiveMatrixFrame (matrix point))
        density prescribed viscosity pair.1 pair.2) (region ×ˢ univ) := by
  let domain := region ×ˢ (univ : Set SpatialPoint)
  have h := metricProfileFlux_contDiffOn_one scale hscale matrix density prescribed region
    hregion hmatrix hdensity hprescribed hpositive
  let mat : CovariantTensor →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.toContinuousLinearMap
  have prod : MapsTo Prod.fst domain region := fun _ hp => hp.1
  have den : ContDiffOn ℝ 1 (fun p : SpatialPoint × SpatialPoint => density p.1) domain :=
    (hdensity.of_le (by simp)).comp contDiffOn_fst prod
  have action : ContDiffOn ℝ 1
      (fun p : SpatialPoint × SpatialPoint => Elliptic.matrixCLM (matrix p.1) p.2) domain :=
    (mat.contDiff.comp_contDiffOn ((hmatrix.of_le (by simp)).comp contDiffOn_fst prod)).clm_apply contDiffOn_snd
  apply (h.add ((contDiffOn_const (c := viscosity)).smul (den.smul action))).congr
  intro p hp
  rw [metricViscousProfileFlux_eq]
  have gram := positiveMatrixFrame_gram (matrix p.1) (hpositive p.1 hp.1).posSemidef
  have actionEq := congrArg (fun A : SpatialPoint →L[ℝ] SpatialPoint => A p.2) gram
  simp only [ContinuousLinearMap.comp_apply] at actionEq
  rw [actionEq]
  rfl

theorem metricProfileSource_gradient_comp_continuousOn (scale : ℝ) (hscale : 0 < scale)
    (matrix tensor : SpatialPoint → CovariantTensor) (density prescribed : SpatialPoint → ℝ)
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (hmatrix : ContDiffOn ℝ ∞ matrix region) (htensor : ContDiffOn ℝ ∞ tensor region)
    (hdensity : ContDiffOn ℝ ∞ density region) (hprescribed : ContDiffOn ℝ 1 prescribed region)
    (hpositive : ∀ point ∈ region, (matrix point).PosDef)
    (scalar : SpatialPoint → ℝ) (hgradient : ContinuousOn (gradient scalar) region) :
    ContinuousOn (fun point => metricProfileSource scale hscale
      (fun other => positiveMatrixFrame (matrix other)) density prescribed
      (fun other => CoordinateInitialData.matrixForm (tensor other)) (gradient prescribed)
      point (gradient scalar point)) region := by
  have hprescribedGradient : ContinuousOn (gradient prescribed) region :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (hprescribed.continuousOn_fderiv_of_isOpen hregion le_rfl)
  have hframe : ContinuousOn (fun point => positiveMatrixFrame (matrix point)) region := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact positiveMatrixFrame_continuous (fun point : region => matrix point)
      hmatrix.continuousOn.domRestrict (fun point => (hpositive point point.property).posSemidef)
  have htensorField : ContinuousOn (fun point => CoordinateInitialData.matrixForm (tensor point)) region :=
    CoordinateInitialData.matrixForm_contDiff.continuous.comp_continuousOn htensor.continuousOn
  have hsource := metricProfileSource_continuous scale hscale
    (fun point : region => positiveMatrixFrame (matrix point)) hframe.domRestrict
    (fun point : region => density point) (fun point : region => prescribed point)
    hdensity.continuousOn.domRestrict hprescribed.continuousOn.domRestrict
    (fun point : region => CoordinateInitialData.matrixForm (tensor point)) htensorField.domRestrict
    (fun point : region => gradient prescribed point) hprescribedGradient.domRestrict
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact hsource.comp (continuous_id.prodMk hgradient.domRestrict)

end
end JSPPenrose.CoupledWarp
