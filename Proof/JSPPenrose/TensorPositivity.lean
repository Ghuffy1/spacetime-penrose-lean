module

public import JSPPenrose.CoordinateConstraints
public import Mathlib.Analysis.Matrix.Order

/-!
Positivity of the metric contractions used in the constraint equations.
The hypotheses here impose positive definiteness on the actual coordinate metric.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open scoped BigOperators Kronecker

def positiveMetricAt (metric : TensorField) (x : SpatialPoint) : Prop :=
  (metric x).PosDef

theorem momentumNormSq_nonneg {metric tensor : TensorField} {x : SpatialPoint}
    (hmetric : positiveMetricAt metric x) :
    0 ≤ momentumNormSq metric tensor x := by
  have h := hmetric.inv.posSemidef.dotProduct_mulVec_nonneg
    (momentumDensity metric tensor x)
  simpa [momentumNormSq, dotProduct, Matrix.mulVec, Finset.mul_sum,
    mul_comm, mul_left_comm, mul_assoc] using h

theorem tensorNormSq_nonneg {metric tensor : TensorField} {x : SpatialPoint}
    (hmetric : positiveMetricAt metric x) :
    0 ≤ tensorNormSq metric tensor x := by
  have hinverse := hmetric.inv.posSemidef
  have h := (hinverse.kronecker hinverse).dotProduct_mulVec_nonneg
    (fun ij : SpatialIndex × SpatialIndex => tensor x ij.1 ij.2)
  simpa [tensorNormSq, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using h

theorem energyDensity_nonneg_of_dominantEnergy {metric tensor : TensorField}
    {x : SpatialPoint} (hdec : dominantEnergyAt metric tensor x) :
    0 ≤ energyDensity metric tensor x :=
  (Real.sqrt_nonneg _).trans hdec

theorem dominantEnergy_iff_squared (metric tensor : TensorField) (x : SpatialPoint) :
    dominantEnergyAt metric tensor x ↔
      0 ≤ energyDensity metric tensor x ∧
        momentumNormSq metric tensor x ≤ (energyDensity metric tensor x) ^ 2 := by
  unfold dominantEnergyAt
  exact Real.sqrt_le_iff

end

end JSPPenrose
