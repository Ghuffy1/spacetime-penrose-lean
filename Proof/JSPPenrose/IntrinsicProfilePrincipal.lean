module

public import JSPPenrose.IntrinsicProfileFlux
public import JSPPenrose.CutViscousLinearForm

/-! Positive viscosity and capillarity give an inverse for the actual intrinsic profile principal. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace NNReal

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicProfilePrincipalMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicProfilePrincipalBorelSpace : BorelSpace M := ⟨rfl⟩

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
  (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ) (hprescribed : Continuous prescribed)

def viscousProfileFunctional (viscosity capillarity : ℝ)
    (function : IntrinsicH1 data domain hcompact) : IntrinsicH1 data domain hcompact →L[ℝ] ℝ :=
  profileFluxFunctional data hcompact scale hscale prescribed hprescribed function +
    cutViscousLinearForm data hcompact viscosity capillarity function

def viscousProfilePrincipal (viscosity capillarity : ℝ)
    (function : IntrinsicH1 data domain hcompact) : IntrinsicH1 data domain hcompact :=
  (InnerProductSpace.toDual ℝ (IntrinsicH1 data domain hcompact)).symm
    (viscousProfileFunctional data hcompact scale hscale prescribed hprescribed viscosity capillarity function)

theorem viscousProfilePrincipal_pairing (viscosity capillarity : ℝ)
    (function test : IntrinsicH1 data domain hcompact) :
    inner ℝ (viscousProfilePrincipal data hcompact scale hscale prescribed hprescribed
      viscosity capillarity function) test =
      profileFluxFunctional data hcompact scale hscale prescribed hprescribed function test +
        viscosity * dirichletForm data hcompact function test +
        capillarity * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) := by
  unfold viscousProfilePrincipal
  rw [InnerProductSpace.toDual_symm_apply]
  simp only [viscousProfileFunctional, cutViscousLinearForm, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply_apply, smul_eq_mul]
  ring

theorem viscousProfilePrincipal_zero (viscosity capillarity : ℝ) :
    viscousProfilePrincipal data hcompact scale hscale prescribed hprescribed viscosity capillarity 0 = 0 := by
  unfold viscousProfilePrincipal viscousProfileFunctional
  rw [profileFluxFunctional_zero, map_zero, add_zero, map_zero]

theorem viscousProfilePrincipal_strongly_monotone
    (viscosity capillarity : ℝ) (hviscosity : 0 < viscosity) (hcapillarity : 0 < capillarity)
    (first second : IntrinsicH1 data domain hcompact) :
    min viscosity capillarity * ‖first - second‖ ^ 2 ≤
      inner ℝ (viscousProfilePrincipal data hcompact scale hscale prescribed hprescribed
        viscosity capillarity first - viscousProfilePrincipal data hcompact scale hscale prescribed
          hprescribed viscosity capillarity second) (first - second) := by
  have hflux := profileFluxFunctional_monotone data hcompact scale hscale prescribed hprescribed first second
  have hgradient := dirichletForm_nonneg data hcompact (first - second)
  have hvalue := sq_nonneg ‖valueMap data hcompact (first - second)‖
  have hgradientTerm := mul_le_mul_of_nonneg_right (min_le_left viscosity capillarity) hgradient
  have hvalueTerm := mul_le_mul_of_nonneg_right (min_le_right viscosity capillarity) hvalue
  have hlinear : cutViscousLinearForm data hcompact viscosity capillarity (first - second) (first - second) =
      viscosity * dirichletForm data hcompact (first - second) (first - second) +
        capillarity * ‖valueMap data hcompact (first - second)‖ ^ 2 := by
    simp only [cutViscousLinearForm, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_self_eq_norm_sq]
  unfold viscousProfilePrincipal
  rw [inner_sub_left, InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
  simp only [viscousProfileFunctional, ContinuousLinearMap.add_apply]
  rw [ContinuousLinearMap.sub_apply] at hflux
  rw [map_sub (cutViscousLinearForm data hcompact viscosity capillarity), sub_apply] at hlinear
  rw [dirichletForm_self] at hgradient hgradientTerm hlinear
  linarith

theorem viscousProfilePrincipal_lipschitz (viscosity capillarity : ℝ)
    (first second : IntrinsicH1 data domain hcompact) :
    ‖viscousProfilePrincipal data hcompact scale hscale prescribed hprescribed viscosity capillarity first -
      viscousProfilePrincipal data hcompact scale hscale prescribed hprescribed viscosity capillarity second‖ ≤
      (Real.exp 1 + (|viscosity| + |capillarity - viscosity|)) * ‖first - second‖ := by
  have hflux := (profileFluxFunctional_lipschitz data hcompact scale hscale prescribed hprescribed).norm_sub_le
    first second
  have hlinear := cutViscousLinearForm_bound data hcompact viscosity capillarity (first - second)
  rw [map_sub] at hlinear
  change ‖(InnerProductSpace.toDual ℝ (IntrinsicH1 data domain hcompact)).symm
      (viscousProfileFunctional data hcompact scale hscale prescribed hprescribed viscosity capillarity first) -
    (InnerProductSpace.toDual ℝ (IntrinsicH1 data domain hcompact)).symm
      (viscousProfileFunctional data hcompact scale hscale prescribed hprescribed viscosity capillarity second)‖ ≤ _
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  have hsplit : viscousProfileFunctional data hcompact scale hscale prescribed hprescribed viscosity capillarity first -
      viscousProfileFunctional data hcompact scale hscale prescribed hprescribed viscosity capillarity second =
      (profileFluxFunctional data hcompact scale hscale prescribed hprescribed first -
        profileFluxFunctional data hcompact scale hscale prescribed hprescribed second) +
          (cutViscousLinearForm data hcompact viscosity capillarity first -
            cutViscousLinearForm data hcompact viscosity capillarity second) := by
    unfold viscousProfileFunctional
    abel
  rw [hsplit]
  apply (norm_add_le _ _).trans
  rw [add_mul]
  exact add_le_add hflux hlinear

theorem exists_viscousProfilePrincipal_inverse
    (viscosity capillarity : ℝ) (hviscosity : 0 < viscosity) (hcapillarity : 0 < capillarity) :
    ∃ inverse : IntrinsicH1 data domain hcompact → IntrinsicH1 data domain hcompact,
      (∀ source, viscousProfilePrincipal data hcompact scale hscale prescribed hprescribed
        viscosity capillarity (inverse source) = source) ∧
      (∀ function, inverse (viscousProfilePrincipal data hcompact scale hscale prescribed hprescribed
        viscosity capillarity function) = function) ∧
      LipschitzWith ⟨(min viscosity capillarity)⁻¹,
        (inv_pos.mpr (lt_min hviscosity hcapillarity)).le⟩ inverse := by
  exact exists_lipschitz_inverse_of_stronglyMonotone
    (viscousProfilePrincipal data hcompact scale hscale prescribed hprescribed viscosity capillarity)
    (min viscosity capillarity)
    (Real.exp 1 + (|viscosity| + |capillarity - viscosity|))
    (lt_min hviscosity hcapillarity) (by positivity)
    (viscousProfilePrincipal_strongly_monotone data hcompact scale hscale prescribed hprescribed
      viscosity capillarity hviscosity hcapillarity)
    (viscousProfilePrincipal_lipschitz data hcompact scale hscale prescribed hprescribed viscosity capillarity)

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
