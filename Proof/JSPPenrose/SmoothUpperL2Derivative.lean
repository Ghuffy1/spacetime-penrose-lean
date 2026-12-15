module

public import JSPPenrose.TangentialL2FluxEquation
public import JSPPenrose.WeakHessianSymmetry

/-! A classical derivative in the open upper region identifies an L2 weak derivative. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

theorem hasWeakDerivOn_of_C1_L2
    (region : Set SpatialPoint) (hopen : IsOpen region) (direction : SpatialIndex)
    (function : SpatialPoint → ℝ) (hfunction : ContDiffOn ℝ 1 function region)
    (value derivative : L2D region)
    (hvalue : (value : SpatialPoint → ℝ) =ᵐ[volume.restrict region] function)
    (hderivative : (derivative : SpatialPoint → ℝ) =ᵐ[volume.restrict region] partialD direction function) :
    HasWeakDerivOn region direction value derivative := by
  intro test htest hcompact hsupport
  have hclassical := setIntegral_mul_partialD_eq_neg hopen hfunction htest hcompact hsupport direction
  have hleft : (∫ point in region, value point * partialD direction test point) =
      ∫ point in region, function point * partialD direction test point :=
    integral_congr_ae (hvalue.mono fun point hpoint => by dsimp only; rw [hpoint])
  have hright : (∫ point in region, derivative point * test point) =
      ∫ point in region, partialD direction function point * test point :=
    integral_congr_ae (hderivative.mono fun point hpoint => by dsimp only; rw [hpoint])
  rw [hleft, hright]
  exact hclassical

theorem weak_gradient_eq_classical_on_open
    (region : Set SpatialPoint) (hopen : IsOpen region)
    (function : SpatialPoint → ℝ) (hfunction : ContDiffOn ℝ 1 function region)
    (weakGradient : SpatialIndex → SpatialPoint → ℝ)
    (hweak : HasWeakGradOn region function weakGradient)
    (hlocal : ∀ direction, LocallyIntegrableOn (weakGradient direction) region volume) :
    ∀ direction, weakGradient direction =ᵐ[volume.restrict region] partialD direction function := by
  intro direction
  have hclassical : HasWeakDerivAlong volume (EuclideanSpace.single direction 1) region function
      (partialD direction function) := by
    intro test htest hcompact hsupport
    exact setIntegral_mul_partialD_eq_neg hopen hfunction htest hcompact hsupport direction
  have hpartialContinuous : ContinuousOn (partialD direction function) region :=
    (hfunction.continuousOn_fderiv_of_isOpen hopen le_rfl).clm_apply continuousOn_const
  exact ((hasWeakGradOn_iff.mp hweak) direction).ae_eq hopen (hlocal direction)
    (hpartialContinuous.locallyIntegrableOn hopen.measurableSet) hclassical

end

end JSPPenrose
