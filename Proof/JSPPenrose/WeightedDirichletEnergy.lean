module

public import JSPPenrose.BoundedL2Multiplier
public import JSPPenrose.DirichletGraphCompactness
public import JSPPenrose.PositiveMatrixFrame

/-! Weighted gradient and value maps on the original zero-boundary graph space. -/

@[expose] public section

namespace JSPPenrose.WeightedDirichlet

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {dimension : ℕ} {domain : Set (EuclideanSpace ℝ (Fin dimension))}

def gradientMap (coefficient : EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] EuclideanSpace ℝ (Fin dimension))
    (hmeasurable : AEStronglyMeasurable coefficient (volume.restrict domain))
    (bound : ℝ) (hbound : ∀ᵐ point ∂volume.restrict domain, ‖coefficient point‖ ≤ bound) :
    EllipticPdes.H1Graph.H01 volume domain →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict domain) :=
  (BoundedL2Multiplier.field coefficient hmeasurable bound hbound).comp
    (EllipticPdes.H1Graph.gradL.comp (EllipticPdes.H1Graph.H01 volume domain).subtypeL)

def valueMap (weight : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (hmeasurable : AEStronglyMeasurable weight (volume.restrict domain))
    (bound : ℝ) (hbound : ∀ᵐ point ∂volume.restrict domain, ‖weight point‖ ≤ bound) :
    EllipticPdes.H1Graph.H01 volume domain →L[ℝ] Lp ℝ 2 (volume.restrict domain) :=
  (BoundedL2Multiplier.scalar weight hmeasurable bound hbound).comp
    (EllipticPdes.H1Graph.embL2 volume domain)

theorem gradientMap_ae (coefficient : EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] EuclideanSpace ℝ (Fin dimension))
    (hmeasurable : AEStronglyMeasurable coefficient (volume.restrict domain))
    (bound : ℝ) (hbound : ∀ᵐ point ∂volume.restrict domain, ‖coefficient point‖ ≤ bound)
    (function : EllipticPdes.H1Graph.H01 volume domain) :
    gradientMap coefficient hmeasurable bound hbound function =ᵐ[volume.restrict domain]
      fun point => coefficient point
        (EllipticPdes.H1Graph.gradL (function : EllipticPdes.H1Graph volume domain) point) :=
  BoundedL2Multiplier.field_ae coefficient hmeasurable bound hbound _

theorem valueMap_ae (weight : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (hmeasurable : AEStronglyMeasurable weight (volume.restrict domain))
    (bound : ℝ) (hbound : ∀ᵐ point ∂volume.restrict domain, ‖weight point‖ ≤ bound)
    (function : EllipticPdes.H1Graph.H01 volume domain) :
    valueMap weight hmeasurable bound hbound function =ᵐ[volume.restrict domain]
      fun point => weight point *
        EllipticPdes.H1Graph.fnL (function : EllipticPdes.H1Graph volume domain) point :=
  BoundedL2Multiplier.scalar_ae weight hmeasurable bound hbound _

theorem valueMap_compact (hdomain : MeasurableSet domain) (hbounded : Bornology.IsBounded domain)
    (weight : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (hmeasurable : AEStronglyMeasurable weight (volume.restrict domain))
    (bound : ℝ) (hbound : ∀ᵐ point ∂volume.restrict domain, ‖weight point‖ ≤ bound) :
    IsCompactOperator (valueMap weight hmeasurable bound hbound) :=
  (DirichletGraph.value_compact hdomain hbounded).clm_comp
    (BoundedL2Multiplier.scalar weight hmeasurable bound hbound)

theorem energy_lower (coefficient : EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] EuclideanSpace ℝ (Fin dimension))
    (hcoefficient : AEStronglyMeasurable coefficient (volume.restrict domain))
    (coefficientBound : ℝ)
    (hcoefficientBound : ∀ᵐ point ∂volume.restrict domain, ‖coefficient point‖ ≤ coefficientBound)
    (weight : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (hweight : AEStronglyMeasurable weight (volume.restrict domain))
    (weightBound : ℝ)
    (hweightBound : ∀ᵐ point ∂volume.restrict domain, ‖weight point‖ ≤ weightBound)
    (lower : ℝ)
    (hgradient : ∀ᵐ point ∂volume.restrict domain, ∀ vector : EuclideanSpace ℝ (Fin dimension),
      lower * ‖vector‖ ^ 2 ≤ ‖coefficient point vector‖ ^ 2)
    (hvalue : ∀ᵐ point ∂volume.restrict domain, lower ≤ weight point ^ 2)
    (function : EllipticPdes.H1Graph.H01 volume domain) :
    lower * ‖function‖ ^ 2 ≤
      ‖gradientMap coefficient hcoefficient coefficientBound hcoefficientBound function‖ ^ 2 +
      ‖valueMap weight hweight weightBound hweightBound function‖ ^ 2 := by
  have hgradientNorm := BoundedL2Multiplier.field_norm_sq_lower coefficient hcoefficient
    coefficientBound hcoefficientBound lower hgradient
    (EllipticPdes.H1Graph.gradL (function : EllipticPdes.H1Graph volume domain))
  have hvalueNorm := BoundedL2Multiplier.scalar_norm_sq_lower weight hweight
    weightBound hweightBound lower hvalue
    (EllipticPdes.H1Graph.fnL (function : EllipticPdes.H1Graph volume domain))
  change lower * ‖(function : EllipticPdes.H1Graph volume domain)‖ ^ 2 ≤ _
  rw [EllipticPdes.H1Graph.norm_sq_eq, mul_add]
  exact add_le_add hvalueNorm hgradientNorm |>.trans_eq (add_comm _ _)

end

end JSPPenrose.WeightedDirichlet

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

def densityFrame (matrix : SpatialPoint → CovariantTensor) (density : SpatialPoint → ℝ)
    (point : SpatialPoint) : SpatialPoint →L[ℝ] SpatialPoint :=
  Real.sqrt (density point) • positiveMatrixFrame (matrix point)

theorem densityFrame_continuous (matrix : SpatialPoint → CovariantTensor)
    (hmatrix : Continuous matrix) (hpositive : ∀ point, (matrix point).PosSemidef)
    (density : SpatialPoint → ℝ) (hdensity : Continuous density) :
    Continuous (densityFrame matrix density) :=
  (Real.continuous_sqrt.comp hdensity).smul (positiveMatrixFrame_continuous matrix hmatrix hpositive)

theorem exists_density_weighted_dirichlet_maps (domain : Set SpatialPoint)
    (hdomain : MeasurableSet domain) (hbounded : Bornology.IsBounded domain)
    (matrix : SpatialPoint → CovariantTensor) (density : SpatialPoint → ℝ)
    (hframe : AEStronglyMeasurable (fun point => positiveMatrixFrame (matrix point))
      (volume.restrict domain))
    (hdensity : AEStronglyMeasurable density (volume.restrict domain))
    (matrixBound densityLower densityUpper matrixLower : ℝ)
    (hdensityLower : 0 < densityLower) (hmatrixLower : 0 < matrixLower)
    (hpositive : ∀ᵐ point ∂volume.restrict domain, (matrix point).PosSemidef)
    (hmatrixBound : ∀ᵐ point ∂volume.restrict domain, ‖matrix point‖ ≤ matrixBound)
    (hdensityBounds : ∀ᵐ point ∂volume.restrict domain,
      densityLower ≤ density point ∧ density point ≤ densityUpper)
    (hmatrixCoercive : ∀ᵐ point ∂volume.restrict domain, ∀ vector : SpatialPoint,
      matrixLower * ‖vector‖ ^ 2 ≤ inner ℝ vector (Elliptic.matrixCLM (matrix point) vector)) :
    ∃ (gradient : EllipticPdes.H1Graph.H01 volume domain →L[ℝ] Lp SpatialPoint 2 (volume.restrict domain))
      (value : EllipticPdes.H1Graph.H01 volume domain →L[ℝ] Lp ℝ 2 (volume.restrict domain)),
      IsCompactOperator value ∧
      (∀ function, gradient function =ᵐ[volume.restrict domain] fun point =>
        densityFrame matrix density point
          (EllipticPdes.H1Graph.gradL (function : EllipticPdes.H1Graph volume domain) point)) ∧
      (∀ function, value function =ᵐ[volume.restrict domain] fun point =>
        Real.sqrt (density point) *
          EllipticPdes.H1Graph.fnL (function : EllipticPdes.H1Graph volume domain) point) ∧
      0 < densityLower * min matrixLower 1 ∧
      ∀ function, (densityLower * min matrixLower 1) * ‖function‖ ^ 2 ≤
        ‖gradient function‖ ^ 2 + ‖value function‖ ^ 2 := by
  have hweight : AEStronglyMeasurable (fun point => Real.sqrt (density point))
      (volume.restrict domain) := Real.continuous_sqrt.comp_aestronglyMeasurable hdensity
  have hcoefficient : AEStronglyMeasurable (densityFrame matrix density) (volume.restrict domain) :=
    continuous_smul.comp_aestronglyMeasurable₂ hweight hframe
  have hweightBound : ∀ᵐ point ∂volume.restrict domain,
      ‖Real.sqrt (density point)‖ ≤ Real.sqrt densityUpper := by
    filter_upwards [hdensityBounds] with point hpoint
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hpoint.2
  have hcoefficientBound : ∀ᵐ point ∂volume.restrict domain,
      ‖densityFrame matrix density point‖ ≤ Real.sqrt densityUpper * Real.sqrt matrixBound := by
    filter_upwards [hpositive, hmatrixBound, hweightBound] with point hpositivePoint hmatrixPoint hweightPoint
    rw [densityFrame, norm_smul]
    exact mul_le_mul hweightPoint (positiveMatrixFrame_norm_bound _ hpositivePoint _ hmatrixPoint)
      (norm_nonneg _) (Real.sqrt_nonneg _)
  have hgradient : ∀ᵐ point ∂volume.restrict domain, ∀ vector : SpatialPoint,
      (densityLower * min matrixLower 1) * ‖vector‖ ^ 2 ≤ ‖densityFrame matrix density point vector‖ ^ 2 := by
    filter_upwards [hpositive, hdensityBounds, hmatrixCoercive] with point hpositivePoint hdensityPoint hmatrixPoint
    intro vector
    have hdensityNonnegative := hdensityLower.le.trans hdensityPoint.1
    calc
      _ ≤ (densityLower * matrixLower) * ‖vector‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (min_le_left matrixLower 1) hdensityLower.le) (sq_nonneg _)
      _ = densityLower * (matrixLower * ‖vector‖ ^ 2) := by ring
      _ ≤ density point * inner ℝ vector (Elliptic.matrixCLM (matrix point) vector) :=
        mul_le_mul hdensityPoint.1 (hmatrixPoint vector)
          (mul_nonneg hmatrixLower.le (sq_nonneg _)) hdensityNonnegative
      _ = ‖densityFrame matrix density point vector‖ ^ 2 := by
        rw [densityFrame, ContinuousLinearMap.smul_apply, norm_smul, mul_pow,
          Real.norm_eq_abs, sq_abs, Real.sq_sqrt hdensityNonnegative,
          positiveMatrixFrame_norm_sq _ hpositivePoint]
  have hvalue : ∀ᵐ point ∂volume.restrict domain,
      densityLower * min matrixLower 1 ≤ Real.sqrt (density point) ^ 2 := by
    filter_upwards [hdensityBounds] with point hpoint
    rw [Real.sq_sqrt (hdensityLower.le.trans hpoint.1)]
    calc
      _ ≤ densityLower * 1 := mul_le_mul_of_nonneg_left (min_le_right matrixLower 1) hdensityLower.le
      _ ≤ density point := by simpa only [mul_one] using hpoint.1
  refine ⟨WeightedDirichlet.gradientMap (densityFrame matrix density) hcoefficient
      (Real.sqrt densityUpper * Real.sqrt matrixBound) hcoefficientBound,
    WeightedDirichlet.valueMap (fun point => Real.sqrt (density point)) hweight
      (Real.sqrt densityUpper) hweightBound, ?_, ?_, ?_, ?_, ?_⟩
  · exact WeightedDirichlet.valueMap_compact hdomain hbounded _ hweight _ hweightBound
  · exact WeightedDirichlet.gradientMap_ae _ hcoefficient _ hcoefficientBound
  · exact WeightedDirichlet.valueMap_ae _ hweight _ hweightBound
  · exact mul_pos hdensityLower (lt_min hmatrixLower zero_lt_one)
  · exact WeightedDirichlet.energy_lower _ hcoefficient _ hcoefficientBound _ hweight _
      hweightBound _ hgradient hvalue

end

end JSPPenrose.CoupledWarp
