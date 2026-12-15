module

public import JSPPenrose.IntrinsicProfileCoercivity

/-! The zero-viscosity principal operator is coercive on bounded intrinsic gradients. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
open CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance zeroPrincipalMeasurableSpace : MeasurableSpace M := borel M
local instance zeroPrincipalBorelSpace : BorelSpace M := ⟨rfl⟩

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
  (scale : ℝ) (hscale : 4 ≤ scale) (prescribed : M → ℝ) (hprescribed : Continuous prescribed)

def profileViscosityCorrection : IntrinsicH1 data domain hcompact →L[ℝ] IntrinsicH1 data domain hcompact :=
  (InnerProductSpace.toDual ℝ (IntrinsicH1 data domain hcompact)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (dirichletForm data hcompact)

theorem profileViscosityCorrection_pairing
    (function test : IntrinsicH1 data domain hcompact) :
    inner ℝ (profileViscosityCorrection data hcompact function) test =
      dirichletForm data hcompact function test := by
  change inner ℝ ((InnerProductSpace.toDual ℝ (IntrinsicH1 data domain hcompact)).symm
    (dirichletForm data hcompact function)) test = _
  exact InnerProductSpace.toDual_symm_apply

theorem viscousProfilePrincipal_eq_zero_add_correction
    (viscosity capillarity : ℝ) (function : IntrinsicH1 data domain hcompact) :
    viscousProfilePrincipal data hcompact scale (by linarith) prescribed hprescribed viscosity capillarity function =
      viscousProfilePrincipal data hcompact scale (by linarith) prescribed hprescribed 0 capillarity function +
        viscosity • profileViscosityCorrection data hcompact function := by
  apply ext_inner_right ℝ
  intro test
  simp only [inner_add_left, real_inner_smul_left, viscousProfilePrincipal_pairing,
    profileViscosityCorrection_pairing, zero_mul, add_zero]
  ring

theorem zeroProfilePrincipal_coercive_on_bounded_gradients
    (valueBound slopeBound capillarity : ℝ)
    (hvalueBound : 0 ≤ valueBound) (hslopeBound : 0 ≤ slopeBound) (hcapillarity : 0 < capillarity)
    (hvalue : ∀ point ∈ closure domain, |prescribed point| ≤ valueBound)
    (first second : IntrinsicH1 data domain hcompact)
    (hfirst : ∀ᵐ point ∂data.volume, gradientMagnitude data hcompact first point ≤ slopeBound)
    (hsecond : ∀ᵐ point ∂data.volume, gradientMagnitude data hcompact second point ≤ slopeBound) :
    min (profileCoercivity scale valueBound (slopeBound + 1)) capillarity * ‖first - second‖ ^ 2 ≤
      inner ℝ (viscousProfilePrincipal data hcompact scale (by linarith) prescribed hprescribed 0 capillarity first -
        viscousProfilePrincipal data hcompact scale (by linarith) prescribed hprescribed 0 capillarity second)
        (first - second) := by
  let ellipticity := profileCoercivity scale valueBound (slopeBound + 1)
  have hflux := profileFluxFunctional_coercive_on_bounded_gradients data hcompact scale hscale
    prescribed hprescribed valueBound slopeBound hvalueBound hslopeBound hvalue first second hfirst hsecond
  have hgradient := dirichletForm_nonneg data hcompact (first - second)
  have hvalueNorm := sq_nonneg ‖valueMap data hcompact (first - second)‖
  have hgradientTerm := mul_le_mul_of_nonneg_right (min_le_left ellipticity capillarity) hgradient
  have hvalueTerm := mul_le_mul_of_nonneg_right (min_le_right ellipticity capillarity) hvalueNorm
  have hpairing : inner ℝ
      (viscousProfilePrincipal data hcompact scale (by linarith) prescribed hprescribed 0 capillarity first -
        viscousProfilePrincipal data hcompact scale (by linarith) prescribed hprescribed 0 capillarity second)
      (first - second) =
        (profileFluxFunctional data hcompact scale (by linarith) prescribed hprescribed first -
          profileFluxFunctional data hcompact scale (by linarith) prescribed hprescribed second) (first - second) +
            capillarity * ‖valueMap data hcompact (first - second)‖ ^ 2 := by
    have hvaluePair :
        inner ℝ (valueMap data hcompact first) (valueMap data hcompact (first - second)) -
          inner ℝ (valueMap data hcompact second) (valueMap data hcompact (first - second)) =
            ‖valueMap data hcompact (first - second)‖ ^ 2 := by
      rw [← inner_sub_left, ← map_sub, real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, viscousProfilePrincipal_pairing, zero_mul, add_zero,
      ContinuousLinearMap.sub_apply]
    nlinarith only [congrArg (fun value : ℝ => capillarity * value) hvaluePair]
  rw [hpairing]
  rw [dirichletForm_self] at hflux hgradientTerm
  dsimp only [ellipticity] at *
  nlinarith only [hflux, hgradientTerm, hvalueTerm]

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
