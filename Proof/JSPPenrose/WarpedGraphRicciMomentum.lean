module

public import JSPPenrose.HessianRicciIdentity
public import JSPPenrose.WarpedGraphMomentum

/-!
The momentum of the actual variable-lapse graph tensor in terms of the
original metric's Ricci tensor. The Hessian commutator supplies the
curvature term, with the same scalar and metric throughout.
-/

@[expose] public section

namespace JSPPenrose.WarpedGraph

noncomputable section

open Matrix
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

theorem momentumDensity_auxiliaryTensor_ricci
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row))
    (hbase : ContDiffAt ℝ 2 base point) (hlapse : ContDiffAt ℝ 2 lapse point)
    (hfunction : ContDiffAt ℝ 3 function point) (index : SpatialIndex) :
    momentumDensity base (auxiliaryTensor base lapse function) point index =
      -(lapse point * (∑ row, coordinateRicci base point row index *
            coordinateGradient base function point row) +
          coordinateLaplacian base lapse point * partialDerivative index function point -
          ∑ row, coordinateHessian base lapse point index row *
            coordinateGradient base function point row) / weight base lapse function point +
        ((∑ row, ∑ column, (base point)⁻¹ row column *
            partialDerivative row (weight base lapse function) point *
            unnormalizedTensor base lapse function point column index) -
          partialDerivative index (weight base lapse function) point *
            tensorTrace base (unnormalizedTensor base lapse function) point) /
          (weight base lapse function point) ^ 2 := by
  rw [momentumDensity_auxiliaryTensor base lapse function hpositive hsymmetric hbase hlapse hfunction,
    momentumDensity_coordinateHessian base function hbase hfunction hpositive hsymmetric]

end

end JSPPenrose.WarpedGraph
