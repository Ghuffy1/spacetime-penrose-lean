import JSPPenrose.CollarTensorDerivative
import JSPPenrose.CollarScalarCurvatureAlgebra
import JSPPenrose.EllipticCoordinateOperator

/-!
Actual second jets of the collar metric and the differentiated leaf
evolution equation, ready for the scalar-curvature contraction.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Filter Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

theorem collar_secondPartial_comm {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hfunction : ContDiffAt ℝ 2 function point) (first second : SpatialIndex) :
    partialDerivative first (partialDerivative second function) point =
      partialDerivative second (partialDerivative first function) point := by
  rw [Elliptic.secondPartial_eq_fderiv_fderiv hfunction,
    Elliptic.secondPartial_eq_fderiv_fderiv hfunction]
  exact (hfunction.isSymmSndFDerivAt (by simp)).eq _ _

theorem leafPartial_comm {leaf : LeafMetricField} {point : SpatialPoint}
    (hleaf : ContDiffAt ℝ ∞ leaf point) (first second : SpatialIndex) :
    leafPartial first (leafPartial second leaf) point =
      leafPartial second (leafPartial first leaf) point := by
  ext row column
  exact collar_secondPartial_comm
    (((SurfaceCalculus.entryMap row column).contDiff.contDiffAt.comp point hleaf).of_le (by simp)) first second

theorem leafPartial_symmetric (leaf : LeafMetricField)
    (hsymmetric : ∀ other first second, leaf other first second = leaf other second first)
    (point : SpatialPoint) (index first : SpatialIndex) (row column : Fin 2) :
    leafPartial index (leafPartial first leaf) point row column =
      leafPartial index (leafPartial first leaf) point column row := by
  unfold leafPartial
  rw [show (fun other => leaf other row column) = (fun other => leaf other column row)
    from funext (fun other => hsymmetric other row column)]

theorem partialDerivative_blockMetric_second {lapse : SpatialPoint → ℝ} {leaf : LeafMetricField}
    {point : SpatialPoint} (hlapse : ContDiffAt ℝ ∞ lapse point) (hleaf : ContDiffAt ℝ ∞ leaf point)
    (first second row column : SpatialIndex) :
    tensorPartialDerivative first (tensorPartialDerivative second (blockMetric lapse leaf)) point row column =
      blockSecondDerivative (lapse point) (fun direction => partialDerivative direction lapse point)
        (fun direction index => partialDerivative direction (partialDerivative index lapse) point)
        (fun direction index => leafPartial direction (leafPartial index leaf) point)
        first second row column := by
  have hlapseFirst := hlapse.differentiableAt (by simp)
  have hleafFirst := hleaf.differentiableAt (by simp)
  have hpartial : DifferentiableAt ℝ (partialDerivative second lapse) point :=
    ((hlapse.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hlapseNear : ∀ᶠ other in 𝓝 point, DifferentiableAt ℝ lapse other :=
    ((hlapse.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
      fun _ h => h.differentiableAt (by simp)
  have hleafNear : ∀ᶠ other in 𝓝 point, DifferentiableAt ℝ leaf other :=
    ((hleaf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
      fun _ h => h.differentiableAt (by simp)
  have hequal : (fun other => tensorPartialDerivative second (blockMetric lapse leaf) other row column)
      =ᶠ[𝓝 point] (fun other =>
        blockDerivative (lapse other) (fun direction => partialDerivative direction lapse other)
          (fun direction => leafPartial direction leaf other) second row column) := by
    filter_upwards [hlapseNear, hleafNear] with other hlapseOther hleafOther
    exact partialDerivative_blockMetric hlapseOther hleafOther second row column
  have hderivative := congrArg
    (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection first))
    (hequal.fderiv_eq (𝕜 := ℝ))
  change tensorPartialDerivative first (tensorPartialDerivative second (blockMetric lapse leaf))
      point row column = partialDerivative first (fun other =>
        blockDerivative (lapse other) (fun direction => partialDerivative direction lapse other)
          (fun direction => leafPartial direction leaf other) second row column) point at hderivative
  rw [hderivative]
  refine Fin.cases ?_ (fun row => ?_) row
  · refine Fin.cases ?_ (fun column => ?_) column
    · change partialDerivative first (fun other => 2 * lapse other * partialDerivative second lapse other) point = _
      have hproduct := partialDerivative_mul (hlapseFirst.const_mul 2) hpartial first
      have hconstant := congrArg
        (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection first))
        (fderiv_const_mul hlapseFirst 2)
      change partialDerivative first (fun other => 2 * lapse other) point =
        2 * partialDerivative first lapse point at hconstant
      rw [hconstant] at hproduct
      exact hproduct
    · exact partialDerivative_const first 0 point
  · refine Fin.cases ?_ (fun column => ?_) column
    · exact partialDerivative_const first 0 point
    · rfl

theorem leafEvolution_derivative {lapse coefficient : SpatialPoint → ℝ}
    {leaf : LeafMetricField} {point : SpatialPoint}
    (hlapse : DifferentiableAt ℝ lapse point) (hcoefficient : DifferentiableAt ℝ coefficient point)
    (hleaf : DifferentiableAt ℝ leaf point)
    (hevolution : ∀ᶠ other in 𝓝 point,
      leafPartial 0 leaf other = (-2 * lapse other * coefficient other) • leaf other)
    (direction : SpatialIndex) :
    leafPartial direction (leafPartial 0 leaf) point =
      (-2 * (partialDerivative direction lapse point * coefficient point +
        lapse point * partialDerivative direction coefficient point)) • leaf point +
          (-2 * lapse point * coefficient point) • leafPartial direction leaf point := by
  ext row column
  have hequal : (fun other => leafPartial 0 leaf other row column) =ᶠ[𝓝 point]
      (fun other => (-2 * lapse other * coefficient other) * leaf other row column) :=
    hevolution.mono fun other h => congrArg (fun matrix : LeafMatrix => matrix row column) h
  have hderivative := congrArg
    (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection direction))
    (hequal.fderiv_eq (𝕜 := ℝ))
  change leafPartial direction (leafPartial 0 leaf) point row column =
    partialDerivative direction (fun other => (-2 * lapse other * coefficient other) * leaf other row column)
      point at hderivative
  rw [hderivative]
  have hentry := (SurfaceCalculus.entryMap row column).differentiableAt.comp point hleaf
  erw [partialDerivative_mul ((hlapse.const_mul (-2)).mul hcoefficient) hentry,
    partialDerivative_mul (hlapse.const_mul (-2)) hcoefficient]
  have hconstant := congrArg
    (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection direction))
    (fderiv_const_mul hlapse (-2))
  change partialDerivative direction (fun other => -2 * lapse other) point =
    -2 * partialDerivative direction lapse point at hconstant
  rw [hconstant]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, leafPartial, Pi.mul_apply]
  rw [show (⇑(SurfaceCalculus.entryMap row column) ∘ leaf) = (fun x => leaf x row column) from rfl]
  ring

end

end JSPPenrose.CollarCoordinates
