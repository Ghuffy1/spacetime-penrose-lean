module

public import JSPPenrose.ShiftedScalarSourceH1

/-!
Finite-order regularity of the actual one-sided regularized scalar source.
Each conclusion loses one derivative of the scalar. The nonzero
regularization keeps the square root smooth, including at a zero gradient.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.RegularizedNorm

noncomputable section

open Set
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

/-- The within-gradient loses one derivative at every finite order. -/
theorem gradientWithin_contDiffWithinAt_order
    {domain : Set SpatialPoint} (hunique : UniqueDiffOn ℝ domain)
    {order : ℕ∞ω} {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hpoint : point ∈ domain)
    (hfunction : ContDiffWithinAt ℝ (order + 1) function domain point) :
    ContDiffWithinAt ℝ order (gradientWithin function domain) domain point := by
  change ContDiffWithinAt ℝ order
    (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm
      (fderivWithin ℝ function domain other)) domain point
  exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp_contDiffWithinAt
    point (hfunction.fderivWithin_right hunique le_rfl hpoint)

/-- The within-gradient on a uniquely differentiable set loses one derivative. -/
theorem gradientWithin_contDiffOn_order
    {domain : Set SpatialPoint} (hunique : UniqueDiffOn ℝ domain)
    {order : ℕ∞ω} {function : SpatialPoint → ℝ}
    (hfunction : ContDiffOn ℝ (order + 1) function domain) :
    ContDiffOn ℝ order (gradientWithin function domain) domain := by
  intro point hpoint
  exact gradientWithin_contDiffWithinAt_order hunique hpoint (hfunction point hpoint)

/-- The source has the regularity of the scalar gradient at a point. -/
theorem weightedCoordinateSourceWithin_contDiffWithinAt_order
    {domain : Set SpatialPoint} (hunique : UniqueDiffOn ℝ domain)
    {order : ℕ∞ω} {point : SpatialPoint} (hpoint : point ∈ domain)
    {coefficient : TensorField} {weight regularizer forcing function : SpatialPoint → ℝ}
    (hcoefficient : ContDiffWithinAt ℝ order coefficient domain point)
    (hweight : ContDiffWithinAt ℝ order weight domain point)
    (hregularizer : ContDiffWithinAt ℝ order regularizer domain point)
    (hforcing : ContDiffWithinAt ℝ order forcing domain point)
    (hfunction : ContDiffWithinAt ℝ (order + 1) function domain point)
    (hpositive : ∀ vector : SpatialPoint,
      0 ≤ ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (scale : ℝ) (hnonzero : scale * regularizer point ≠ 0) :
    ContDiffWithinAt ℝ order
      (weightedCoordinateSourceWithin domain coefficient weight regularizer forcing function scale)
      domain point := by
  have hgradient := gradientWithin_contDiffWithinAt_order hunique hpoint hfunction
  have hoperator : ContDiffWithinAt ℝ order
      (fun other => matrixOperatorMap (coefficient other)) domain point :=
    matrixOperatorMap.contDiff.contDiffAt.comp_contDiffWithinAt point hcoefficient
  have hscaled : ContDiffWithinAt ℝ order
      (fun other => scale * regularizer other) domain point :=
    contDiffWithinAt_const.mul hregularizer
  have hsquare := ((hoperator.clm_apply hgradient).inner ℝ hgradient).add (hscaled.pow 2)
  have hnonzeroSquare :
      ⟪matrixOperatorMap (coefficient point) (gradientWithin function domain point),
        gradientWithin function domain point⟫ + (scale * regularizer point) ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (hpositive _) (sq_pos_of_ne_zero hnonzero)).ne'
  change ContDiffWithinAt ℝ order (fun other => weight other * Real.sqrt
    (⟪matrixOperatorMap (coefficient other) (gradientWithin function domain other),
      gradientWithin function domain other⟫ + (scale * regularizer other) ^ 2) +
        scale * forcing other) domain point
  exact (hweight.mul (hsquare.sqrt hnonzeroSquare)).add
    (contDiffWithinAt_const.mul hforcing)

/-- One-sided C^(k+1) scalar regularity gives C^k of its actual source. -/
theorem weightedCoordinateSourceWithin_contDiffOn_order
    {domain : Set SpatialPoint} (hunique : UniqueDiffOn ℝ domain)
    {order : ℕ∞ω} {coefficient : TensorField}
    {weight regularizer forcing function : SpatialPoint → ℝ}
    (hcoefficient : ContDiffOn ℝ order coefficient domain)
    (hweight : ContDiffOn ℝ order weight domain)
    (hregularizer : ContDiffOn ℝ order regularizer domain)
    (hforcing : ContDiffOn ℝ order forcing domain)
    (hfunction : ContDiffOn ℝ (order + 1) function domain)
    (hpositive : ∀ point ∈ domain, ∀ vector : SpatialPoint,
      0 ≤ ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (scale : ℝ) (hnonzero : ∀ point ∈ domain, scale * regularizer point ≠ 0) :
    ContDiffOn ℝ order
      (weightedCoordinateSourceWithin domain coefficient weight regularizer forcing function scale)
      domain := by
  intro point hpoint
  exact weightedCoordinateSourceWithin_contDiffWithinAt_order hunique hpoint
    (hcoefficient point hpoint) (hweight point hpoint) (hregularizer point hpoint)
    (hforcing point hpoint) (hfunction point hpoint) (hpositive point hpoint)
    scale (hnonzero point hpoint)

/-- Adding the fixed lift preserves the exact derivative-loss statement. -/
theorem shiftedWeightedCoordinateSourceWithin_contDiffOn_order
    {domain : Set SpatialPoint} (hunique : UniqueDiffOn ℝ domain)
    {order : ℕ∞ω} {coefficient : TensorField}
    {weight regularizer forcing lift function : SpatialPoint → ℝ}
    (hcoefficient : ContDiffOn ℝ order coefficient domain)
    (hweight : ContDiffOn ℝ order weight domain)
    (hregularizer : ContDiffOn ℝ order regularizer domain)
    (hforcing : ContDiffOn ℝ order forcing domain)
    (hlift : ContDiffOn ℝ (order + 1) lift domain)
    (hfunction : ContDiffOn ℝ (order + 1) function domain)
    (hpositive : ∀ point ∈ domain, ∀ vector : SpatialPoint,
      0 ≤ ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (scale : ℝ) (hnonzero : ∀ point ∈ domain, scale * regularizer point ≠ 0) :
    ContDiffOn ℝ order
      (shiftedWeightedCoordinateSourceWithin domain coefficient weight regularizer forcing lift function scale)
      domain := by
  exact weightedCoordinateSourceWithin_contDiffOn_order hunique hcoefficient hweight
    hregularizer hforcing (hfunction.add (contDiffOn_const.mul hlift)) hpositive scale hnonzero

end

end JSPPenrose.RegularizedNorm
