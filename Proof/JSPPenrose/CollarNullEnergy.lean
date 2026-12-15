import JSPPenrose.CollarScalarCurvature
import JSPPenrose.CollarMomentum

/-!
Adding the actual Hamiltonian density and unit-normal momentum gives
the intrinsic leaf elliptic expression, with all large collar terms cancelled.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Filter Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

def leafDriftOperator (leaf : LeafMetricField) (mixed : LeafCovectorField)
    (function : SpatialPoint → ℝ) (point : SpatialPoint) : ℝ :=
  -leafLaplacian leaf function point + 2 * leafLapsePairing function leaf mixed point +
    (leafScalarCurvature leaf point / 2 + leafCovectorDivergence leaf mixed point -
      leafCovectorNormSq leaf mixed point) * function point

theorem collar_null_energy
    {lapse coefficient normalCorrection : SpatialPoint → ℝ} {mixed : LeafCovectorField}
    {leaf : LeafMetricField} {point : SpatialPoint}
    (hlapse : ContDiffAt ℝ ∞ lapse point) (hcoefficient : ContDiffAt ℝ ∞ coefficient point)
    (hnormal : DifferentiableAt ℝ normalCorrection point) (hmixed : DifferentiableAt ℝ mixed point)
    (hleaf : ContDiffAt ℝ ∞ leaf point)
    (hlapseNonzero : lapse point ≠ 0) (hleafNonzero : (leaf point).det ≠ 0)
    (hsymmetric : ∀ other first second, leaf other first second = leaf other second first)
    (hevolution : ∀ᶠ other in 𝓝 point,
      leafPartial 0 leaf other = (-2 * lapse other * coefficient other) • leaf other) :
    energyDensity (blockMetric lapse leaf) (collarTensor lapse coefficient normalCorrection mixed leaf) point +
        (∑ index, momentumDensity (blockMetric lapse leaf)
          (collarTensor lapse coefficient normalCorrection mixed leaf) point index * unitNormal lapse point index) =
      leafDriftOperator leaf mixed lapse point / lapse point := by
  rw [collarTensor_energy_correction lapse coefficient normalCorrection mixed leaf point
      hlapseNonzero hleafNonzero (hsymmetric point),
    coordinateScalarCurvature_collar hlapse hcoefficient hleaf hlapseNonzero hleafNonzero hsymmetric hevolution,
    momentumDensity_collar_unitNormal (hlapse.differentiableAt (by simp))
      (hcoefficient.differentiableAt (by simp)) hnormal hmixed (hleaf.differentiableAt (by simp))
      hlapseNonzero hleafNonzero hsymmetric hevolution.self_of_nhds]
  unfold leafDriftOperator
  field_simp [hlapseNonzero]; ring

end

end JSPPenrose.CollarCoordinates
