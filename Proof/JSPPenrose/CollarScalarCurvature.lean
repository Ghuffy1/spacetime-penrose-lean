import JSPPenrose.CollarSecondJets

/-!
The actual coordinate scalar-curvature formula for the prescribed
umbilic collar evolution, derived from its first and second metric jets.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Filter Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

def leafScalarCurvature (leaf : LeafMetricField) (point : SpatialPoint) : ℝ :=
  leafScalarCurvatureJet (leaf point) (fun direction => leafPartial direction leaf point)
    (fun first second => leafPartial first (leafPartial second leaf) point)

def leafLaplacian (leaf : LeafMetricField) (function : SpatialPoint → ℝ) (point : SpatialPoint) : ℝ :=
  ∑ first, ∑ second, (leaf point)⁻¹ first second *
    (partialDerivative first.succ (partialDerivative second.succ function) point -
      ∑ upper, leafChristoffel leaf point upper first second * partialDerivative upper.succ function point)

theorem blockMetric_contDiffAt {lapse : SpatialPoint → ℝ} {leaf : LeafMetricField} {point : SpatialPoint}
    (hlapse : ContDiffAt ℝ ∞ lapse point) (hleaf : ContDiffAt ℝ ∞ leaf point) :
    ContDiffAt ℝ ∞ (blockMetric lapse leaf) point := by
  apply contDiffAt_pi.mpr
  intro first
  apply contDiffAt_pi.mpr
  intro second
  refine Fin.cases ?_ (fun first => ?_) first
  · refine Fin.cases ?_ (fun _ => ?_) second
    · exact hlapse.pow 2
    · exact contDiffAt_const
  · refine Fin.cases ?_ (fun second => ?_) second
    · exact contDiffAt_const
    · exact (SurfaceCalculus.entryMap first second).contDiff.contDiffAt.comp point hleaf

theorem coordinateScalarCurvature_collar
    {lapse coefficient : SpatialPoint → ℝ} {leaf : LeafMetricField} {point : SpatialPoint}
    (hlapse : ContDiffAt ℝ ∞ lapse point) (hcoefficient : ContDiffAt ℝ ∞ coefficient point)
    (hleaf : ContDiffAt ℝ ∞ leaf point)
    (hlapseNonzero : lapse point ≠ 0) (hleafNonzero : (leaf point).det ≠ 0)
    (hsymmetric : ∀ other first second, leaf other first second = leaf other second first)
    (hevolution : ∀ᶠ other in 𝓝 point,
      leafPartial 0 leaf other = (-2 * lapse other * coefficient other) • leaf other) :
    coordinateScalarCurvature (blockMetric lapse leaf) point =
      leafScalarCurvature leaf point - 2 * leafLaplacian leaf lapse point / lapse point -
        6 * coefficient point ^ 2 + 4 * partialDerivative 0 coefficient point / lapse point := by
  have hmetric := blockMetric_contDiffAt hlapse hleaf
  have hdet : (blockMetric lapse leaf point).det ≠ 0 := by
    rw [blockMetric_det]
    exact mul_ne_zero (pow_ne_zero _ hlapseNonzero) hleafNonzero
  rw [coordinateScalarCurvature_eq_metricJet hmetric hdet]
  have hfirst : (fun direction => tensorPartialDerivative direction (blockMetric lapse leaf) point) =
      blockDerivative (lapse point) (fun direction => partialDerivative direction lapse point)
        (fun direction => leafPartial direction leaf point) := by
    funext direction row column
    exact partialDerivative_blockMetric (hlapse.differentiableAt (by simp))
      (hleaf.differentiableAt (by simp)) direction row column
  have hsecond : (fun first second =>
      tensorPartialDerivative first (tensorPartialDerivative second (blockMetric lapse leaf)) point) =
      blockSecondDerivative (lapse point) (fun direction => partialDerivative direction lapse point)
        (fun first second => partialDerivative first (partialDerivative second lapse) point)
        (fun first second => leafPartial first (leafPartial second leaf) point) := by
    funext first second row column
    exact partialDerivative_blockMetric_second hlapse hleaf first second row column
  rw [hfirst, hsecond]
  have hfirstSymmetric (direction : SpatialIndex) (row column : Fin 2) :
      leafPartial direction leaf point row column = leafPartial direction leaf point column row := by
    unfold leafPartial
    rw [show (fun other => leaf other row column) = (fun other => leaf other column row)
      from funext (fun other => hsymmetric other row column)]
  have hscalar := collarScalarCurvatureJet_eq (lapse point) (coefficient point) (leaf point)
    (fun direction => partialDerivative direction lapse point)
    (fun direction => partialDerivative direction coefficient point)
    (fun first second => partialDerivative first (partialDerivative second lapse) point)
    (fun direction => leafPartial direction leaf point)
    (fun first second => leafPartial first (leafPartial second leaf) point)
    hlapseNonzero hleafNonzero (hsymmetric point) hfirstSymmetric
    (fun first second row column => leafPartial_symmetric leaf hsymmetric point first second row column)
    (leafPartial_comm hleaf)
    (collar_secondPartial_comm (hlapse.of_le (by simp)))
    hevolution.self_of_nhds
    (leafEvolution_derivative (hlapse.differentiableAt (by simp))
      (hcoefficient.differentiableAt (by simp)) (hleaf.differentiableAt (by simp)) hevolution)
  exact hscalar

end

end JSPPenrose.CollarCoordinates
