module

public import JSPPenrose.IntrinsicSmoothComposition
public import JSPPenrose.BoundedScalarLpMultiplier

/-!
Testing a completed intrinsic function against its smooth scalar
composition gives the exact weighted gradient energy. The identity is
proved on the smooth generators and extended using continuity of the
Dirichlet form, composition, and the bounded scalar L2 multiplier.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace

namespace JSPPenrose.ManifoldMixedGraph

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance compositionPairingMeasurableSpace : MeasurableSpace M := borel M
local instance compositionPairingBorelSpace : BorelSpace M := ⟨rfl⟩

namespace EnergyGenerator

theorem dirichletForm_smoothComposition
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (function : EnergyGenerator data domain hcompact) :
    IntrinsicH1.dirichletForm data hcompact (function : IntrinsicH1 data domain hcompact)
      (smoothComposition data hcompact scalar hscalar hzero function) =
      ∫ point, deriv scalar ((toSmooth data hcompact function : M → ℝ) point) *
        gradientSize data hcompact function point ^ 2 ∂data.volume := by
  rw [IntrinsicH1.dirichletForm_coe]
  apply integral_congr_ae
  exact Eventually.of_forall fun point => by
    unfold scalarGradientPairingDensity
    rw [smoothComposition_gradient]
    change data.metric.inner point (data.gradient (toSmooth data hcompact function) point)
      (deriv scalar ((toSmooth data hcompact function : M → ℝ) point) •
        data.gradient (toSmooth data hcompact function) point) = _
    rw [map_smul, smul_eq_mul, ← data.tangentNorm_sq]
    rfl

end EnergyGenerator

namespace IntrinsicH1

theorem dirichletForm_smoothComposition
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value, |deriv scalar value| ≤ bound)
    (function : IntrinsicH1 data domain hcompact) :
    dirichletForm data hcompact function (smoothComposition data hcompact scalar hscalar hzero function) =
      inner ℝ (gradientMagnitude data hcompact function)
        (BoundedScalarLpMultiplier.multiply (deriv scalar) (hscalar.continuous_deriv (by simp))
          bound hbound (valueMap data hcompact function) (gradientMagnitude data hcompact function)) := by
  let multiplier := fun value : IntrinsicH1 data domain hcompact =>
    BoundedScalarLpMultiplier.multiply (deriv scalar) (hscalar.continuous_deriv (by simp))
      bound hbound (valueMap data hcompact value) (gradientMagnitude data hcompact value)
  have hmultiplier : Continuous multiplier :=
    (BoundedScalarLpMultiplier.continuous_multiply (deriv scalar)
      (hscalar.continuous_deriv (by simp)) bound hboundNonnegative hbound).comp
        ((valueMap data hcompact).continuous.prodMk (gradientMagnitude_continuous data hcompact))
  refine UniformSpace.Completion.induction_on function ?_ ?_
  · apply isClosed_eq
    · exact ((dirichletForm data hcompact).continuous.comp continuous_id).clm_apply
        (smoothComposition_continuous data hcompact scalar hscalar hzero
          bound hboundNonnegative hbound)
    · exact (gradientMagnitude_continuous data hcompact).inner hmultiplier
  · intro generator
    rw [smoothComposition_coe data hcompact scalar hscalar hzero bound hboundNonnegative hbound,
      EnergyGenerator.dirichletForm_smoothComposition, gradientMagnitude_coe, valueMap_coe, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [EnergyGenerator.gradientSizeLp_ae data hcompact generator,
      BoundedScalarLpMultiplier.multiply_ae (deriv scalar) (hscalar.continuous_deriv (by simp))
        bound hbound (valueMap data hcompact generator) (gradientMagnitude data hcompact generator),
      EnergyGenerator.valueLp_ae data hcompact generator]
      with point hgradient hproduct hvalue
    rw [valueMap_coe, gradientMagnitude_coe] at hproduct
    rw [Real.inner_apply, hgradient, hproduct, hgradient, hvalue]
    ring

theorem dirichletForm_smoothComposition_eq_integral
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value, |deriv scalar value| ≤ bound)
    (function : IntrinsicH1 data domain hcompact) :
    dirichletForm data hcompact function (smoothComposition data hcompact scalar hscalar hzero function) =
      ∫ point, deriv scalar (valueMap data hcompact function point) *
        gradientMagnitude data hcompact function point ^ 2 ∂data.volume := by
  rw [dirichletForm_smoothComposition data hcompact scalar hscalar hzero
    bound hboundNonnegative hbound, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [BoundedScalarLpMultiplier.multiply_ae (deriv scalar)
    (hscalar.continuous_deriv (by simp)) bound hbound
    (valueMap data hcompact function) (gradientMagnitude data hcompact function)] with point hpoint
  rw [Real.inner_apply, hpoint]
  ring

end IntrinsicH1

end JSPPenrose.ManifoldMixedGraph
